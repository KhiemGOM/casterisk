//! The Rust bodies of the `native fn` of `std` (docs/primitives.md, P7). A `native fn` in a C* file of `std` is a
//! signature and no body. The checker reads the signature like any other. The writer puts the text from here in as
//! the body. The arguments are the Rust names that the writer gives them: `v_` and the C* name.
//!
//! Every body here must be safe Rust. A name that is not in this table gives `native-unknown`.

use crate::types::Head;

/// `(C* name, Rust body with its braces)`.
const BODIES: &[(&str, &str)] = &[
    // `syn sorted = sort~;`: a second name has the row of the first one.
    ("[.rotated", "syn [.rotate~"),
    ("$Iter.sorted.by_key", "syn $Iter.sort.by_key~"),
    ("[.sorted.by_key", "syn [.sort.by_key~"),
    ("$Iter.sorted.by", "syn $Iter.sort.by~"),
    ("[.sorted.by", "syn [.sort.by~"),
    ("$Iter.sorted", "syn $Iter.sort~"),
    ("[.sorted", "syn [.sort~"),
    ("$Num.bit.with", "syn $Num.bit.set~"),
    ("$Num.bit.without", "syn $Num.bit.clear~"),
    // Used by tests/native only: they show that a signature, a generic and a text work.
    ("probe_add", "{ v_a + v_b }"),
    ("probe_shout", "{ v_s.to_uppercase() }"),
    ("probe_count", "{ v_items.len() }"),
    ("probe_noop", "{}"),
    // The part of a text between two byte offsets (regex, docs/regex_plan.md). Offsets that are not letter edges give "".
    ("str_cut", "{ v_text.get(v_a..v_b).unwrap_or(\"\") }"),
    ("vec_into_iter", "{ v_v.into_iter() }"),
    ("rng_ln", "{ cstar_rt::ln(v_x) }"),
    ("rng_entropy", "{ use std::hash::{BuildHasher, Hasher}; let mut h = std::collections::hash_map::RandomState::new().build_hasher(); h.write_u64(0x5eed); h.finish() }"),
    ("LineReader.next", "{ v_self.next_line() }"),
    ("fs_line_reader", "{ match cstar_rt::LineReader::open(v_p) { Ok(r) => (0, String::new(), Some(r)), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), None) } }"),
    ("FileOut.put", "{ v_self.put(v_text) }"),
    ("fs_open_out", "{ match if v_create { cstar_rt::FileOut::create(v_p) } else { cstar_rt::FileOut::open(v_p) } { Ok(f) => (0, String::new(), Some(f)), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), None) } }"),
    ("fs_close_out", "{ match v_f.finish() { None => (0, String::new()), Some(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_read", "{ match std::fs::read_to_string(v_p) { Ok(t) => (0, String::new(), t), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), String::new()) } }"),
    ("fs_read_bytes", "{ match std::fs::read(v_p) { Ok(t) => (0, String::new(), t), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), Vec::new()) } }"),
    ("fs_write", "{ use std::io::Write; let done = if v_more { std::fs::OpenOptions::new().append(true).create(true).open(v_p).and_then(|mut f| f.write_all(v_text.as_bytes())) } else { std::fs::write(v_p, v_text) }; match done { Ok(()) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_copy", "{ match std::fs::copy(v_from, v_to) { Ok(_) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_rename", "{ match std::fs::rename(v_from, v_to) { Ok(_) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_remove", "{ match std::fs::remove_file(v_p) { Ok(_) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_exists", "{ std::path::Path::new(v_p).exists() }"),
    ("fs_is_file", "{ std::path::Path::new(v_p).is_file() }"),
    ("fs_is_folder", "{ std::path::Path::new(v_p).is_dir() }"),
    ("fs_size", "{ match std::fs::metadata(v_p) { Ok(m) => (0, String::new(), m.len()), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), 0) } }"),
    ("fs_modified", "{ match std::fs::metadata(v_p).and_then(|m| m.modified()) { Ok(t) => (0, String::new(), t.duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos() as u64)), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), 0) } }"),
    ("fs_list", "{ let mut names = Vec::new(); let read = std::fs::read_dir(v_p); match read { Err(e) => (cstar_rt::io_kind(&e), e.to_string(), names), Ok(entries) => { for entry in entries { match entry { Ok(x) => names.push(x.file_name().to_string_lossy().into_owned()), Err(e) => return (cstar_rt::io_kind(&e), e.to_string(), Vec::new()) } } names.sort(); (0, String::new(), names) } } }"),
    ("fs_make_folder", "{ match std::fs::create_dir_all(v_p) { Ok(_) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_remove_folder", "{ match std::fs::remove_dir(v_p) { Ok(_) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_remove_all", "{ match std::fs::remove_dir_all(v_p) { Ok(_) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("fs_absolute", "{ match std::path::absolute(v_p) { Ok(x) => (0, String::new(), cstar_rt::path_slash(&x)), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), String::new()) } }"),
    ("fs_join", "{ cstar_rt::path_join(&[v_a, v_b]) }"),
    ("fs_name", "{ cstar_rt::path_name(v_p) }"),
    ("fs_stem", "{ cstar_rt::path_stem(v_p) }"),
    ("fs_extension", "{ cstar_rt::path_extension(v_p) }"),
    ("fs_parent", "{ cstar_rt::path_parent(v_p) }"),
    ("fs_with_extension", "{ cstar_rt::path_with_extension(v_p, v_extension) }"),
    // std.process. A program that starts writes on the same screen, so what this one printed is written out first.
    ("$proc_args", "{ std::env::args_os().skip(1).map(|a| a.to_string_lossy().into_owned()).collect() }"),
    ("$proc_exit", "{ cflush(); std::process::exit(v_code) }"),
    ("$proc_env", "{ std::env::var(v_name).ok() }"),
    ("$proc_env_all", "{ let mut all: Vec<(String, String)> = std::env::vars_os().map(|(k, v)| (k.to_string_lossy().into_owned(), v.to_string_lossy().into_owned())).collect(); all.sort(); all }"),
    ("$proc_folder", "{ std::env::current_dir().ok().map(|p| p.to_string_lossy().into_owned()) }"),
    ("$proc_temp_folder", "{ std::env::temp_dir().to_string_lossy().into_owned() }"),
    ("$proc_output", "{ match std::process::Command::new(v_name).args(v_items).output() { Ok(o) => (0, String::new(), o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned(), String::from_utf8_lossy(&o.stderr).into_owned()), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), None, String::new(), String::new()) } }"),
    ("$proc_status", "{ cflush(); match std::process::Command::new(v_name).args(v_items).status() { Ok(s) => (0, String::new(), s.code()), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), None) } }"),
    ("$proc_spawn", "{ cflush(); match std::process::Command::new(v_name).args(v_items).spawn() { Ok(c) => (0, String::new(), Some(c)), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), None) } }"),
    ("$proc_wait", "{ match v_child.wait() { Ok(s) => (0, String::new(), s.code()), Err(e) => (cstar_rt::io_kind(&e), e.to_string(), None) } }"),
    ("$proc_kill", "{ match v_child.kill() { Ok(()) => (0, String::new()), Err(e) => (cstar_rt::io_kind(&e), e.to_string()) } }"),
    ("time_now_nanos", "{ static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new(); START.get_or_init(std::time::Instant::now).elapsed().as_nanos() as u64 }"),
    ("time_wall_nanos", "{ std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos() as u64) }"),
    ("time_sleep_nanos", "{ std::thread::sleep(std::time::Duration::from_nanos(v_n)) }"),
    ("new_owner", "{ static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(1); NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed) }"),
    // A stable hash of a key, for a hash table written in C* (docs/native_plan.md, N2e).
    // The hash of a key for `HTable` (src/std/htable.cst): the standard hasher, for any key type.
    ("htable_slot", "{ cstar_rt::hash_slot(v_k, v_slots) }"),
    ("hash_key", "{ use std::hash::{Hash, Hasher}; let mut hasher = std::collections::hash_map::DefaultHasher::new(); v_k.hash(&mut hasher); hasher.finish() }"),
    // The methods of `native class BTree<K, V>` (the sorted tree of the runtime crate). `Class.method` is the C* name.
    ("BTree.new", "{ struct Order; impl<T: COrd> cstar_rt::Before<T> for Order { fn before(a: &T, b: &T) -> bool { c_before(a, b) } } cstar_rt::Tree::ordered_by::<Order>() }"),
    ("btree_new", "{ struct Order; impl<T: COrd> cstar_rt::Before<T> for Order { fn before(a: &T, b: &T) -> bool { c_before(a, b) } } cstar_rt::Tree::ordered_by::<Order>() }"),
    ("BTree.with_rule", "{ cstar_rt::Tree::with_rule(v_before) }"),
    ("BTree.len", "{ v_self.len() }"),
    ("BTree.insert", "{ v_self.insert(v_key, v_value) }"),
    ("BTree.get", "{ v_self.get(v_key) }"),
    ("BTree.first", "{ v_self.first() }"),
    ("BTree.get_mut", "{ v_self.get_mut(v_key) }"),
    ("BTree.spot", "{ v_self.spot(v_key) }"),
    ("BTree.in_spot", "{ v_self.in_spot(v_spot) }"),
    ("BTree.at_spot", "{ v_self.at_spot(v_spot) }"),
    ("BTree.add", "{ v_self.add(v_key, v_value) }"),
    ("BTree.remove", "{ v_self.remove(v_key).map(|pair| pair.1) }"),
    ("BTree.last", "{ v_self.last() }"),
    ("BTree.first_from", "{ v_self.first_from(v_key) }"),
    ("BTree.first_after", "{ v_self.first_after(v_key) }"),
    ("BTree.last_before", "{ v_self.last_before(v_key) }"),
    ("BTree.pop_first", "{ v_self.pop_first() }"),
    ("BTree.pop_last", "{ v_self.pop_last() }"),
    ("BTree.clear", "{ v_self.clear() }"),
    ("BTree.split_off", "{ v_self.split_off(v_key) }"),
    ("BTree.entries", "{ v_self.iter().collect() }"),
    ("BTree.walk", "{ v_self.iter() }"),
    ("BTree.walk_between", "{ use std::ops::Bound; v_self.range(if v_after { Bound::Excluded(v_a) } else { Bound::Included(v_a) }, if v_incl { Bound::Included(v_b) } else { Bound::Excluded(v_b) }) }"),
    ("BTree.walk_from", "{ use std::ops::Bound; v_self.range(if v_after { Bound::Excluded(v_a) } else { Bound::Included(v_a) }, Bound::Unbounded) }"),
    ("BTree.walk_in", "{ let (lo, hi) = v_r.c_ends(); v_self.range(lo.as_ref(), hi.as_ref()) }"),
    ("BTree.walk_in_mut", "{ let (lo, hi) = v_r.c_ends(); v_self.range_mut(lo.as_ref(), hi.as_ref()) }"),
    ("BTree.walk_to", "{ use std::ops::Bound; v_self.range(Bound::Unbounded, if v_incl { Bound::Included(v_b) } else { Bound::Excluded(v_b) }) }"),
    // The ordered collections of std (plan S): the places to change, a retain, one call for entry, the same-key test.
    ("BTree.entries_mut", "{ v_self.iter_mut() }"),
    ("BTree.between_mut", "{ use std::ops::Bound; let lo = match v_lo { Some(k) => if v_after { Bound::Excluded(k) } else { Bound::Included(k) }, None => Bound::Unbounded }; let hi = match v_hi { Some(k) => if v_incl { Bound::Included(k) } else { Bound::Excluded(k) }, None => Bound::Unbounded }; v_self.range_mut(lo, hi) }"),
    // The methods of text and of a letter (src/std/core_text.cst).
    ("str.len", "{ v_self.chars().count() }"),
    ("str.len.bytes", "{ v_self.len() }"),
    ("str.len.graphemes", "{ cgraphemes(v_self).count() }"),
    ("str.empty?", "{ v_self.is_empty() }"),
    ("str.has?", "{ v_self.contains(v_part) }"),
    ("str.starts?", "{ v_self.starts_with(v_part) }"),
    ("str.ends?", "{ v_self.ends_with(v_part) }"),
    ("str.find", "{ v_self.find(v_part).map(|i| cpos(v_self, i)) }"),
    ("str.find.last", "{ v_self.rfind(v_part).map(|i| cpos(v_self, i)) }"),
    ("str.find.all", "{ v_self.match_indices(v_part).map(move |(i, _)| cpos(v_self, i)) }"),
    ("str.at.byte", "{ usize::try_from(CWhole::c_wide(v_n)).ok().filter(|n| v_self.is_char_boundary(*n)).map(|n| cpos(v_self, n)) }"),
    ("str.at.letter", "{ usize::try_from(CWhole::c_wide(v_n)).ok().and_then(|n| cpos_letter(v_self, n)) }"),
    ("str.iter.positions", "{ v_self.char_indices().map(move |(i, c)| (cpos(v_self, i), c)) }"),
    ("str.bytes", "{ v_self.bytes() }"),
    ("str.trim", "{ v_self.trim() }"),
    ("str.trim.start", "{ v_self.trim_start() }"),
    ("str.trim.end", "{ v_self.trim_end() }"),
    ("$text_trim_start", "{ v_t.trim_start_matches(v_c) }"),
    ("$text_trim_end", "{ v_t.trim_end_matches(v_c) }"),
    ("str.cut.prefix", "{ v_self.strip_prefix(v_part) }"),
    ("str.cut.suffix", "{ v_self.strip_suffix(v_part) }"),
    ("str.split", "{ v_self.split(v_sep) }"),
    ("str.split.words", "{ v_self.split_whitespace() }"),
    ("str.split.lines", "{ v_self.lines() }"),
    ("str.split.graphemes", "{ cgraphemes(v_self) }"),
    ("str.split.keep", "{ v_self.split_inclusive(v_sep) }"),
    ("str.split.backwards", "{ v_self.rsplit(v_sep) }"),
    ("str.split.up_to", "{ v_self.splitn(v_n, v_sep) }"),
    ("str.split.up_to_last", "{ v_self.rsplitn(v_n, v_sep) }"),
    ("str.split.once", "{ v_self.split_once(v_sep) }"),
    ("str.split.last_once", "{ v_self.rsplit_once(v_sep) }"),
    ("str.split.at", "{ cpos_at(v_self, v_at).and_then(|i| v_self.split_at_checked(i)) }"),
    ("str.replace", "{ v_self.replace(v_old, v_new) }"),
    ("str.replace.first", "{ v_self.replacen(v_old, v_new, 1) }"),
    ("str.repeat", "{ v_self.repeat(v_n) }"),
    ("str.escape", "{ v_self.escape_debug().to_string() }"),
    ("str.to.upper", "{ v_self.to_uppercase() }"),
    ("str.to.lower", "{ v_self.to_lowercase() }"),
    ("str.to.alphanumeric", "{ v_self.chars().filter(|c| c.is_alphanumeric()).collect() }"),
    ("str.to.ascii", "{ cto_ascii(v_self) }"),
    ("str.to.ascii.or_replace", "{ cto_ascii_replace(v_self, v_r.s()) }"),
    ("str.push", "{ v_self.push_str(v_text) }"),
    // `~text`: the same with an f-string that was not made into a text (`finish_call` in the writer).
    ("str.push~text", "{ let _ = std::fmt::Write::write_fmt(v_self, v_text); }"),
    ("$text_quoted", "{ format!(\"{v_t:?}\") }"),
    ("$text_push", "{ v_t.push(v_c) }"),
    ("str.pop", "{ v_self.pop() }"),
    ("str.clear", "{ v_self.clear() }"),
    ("str.reverse", "{ *v_self = v_self.chars().rev().collect() }"),
    ("str.insert", "{ cstr_insert(v_self, v_at, v_text) }"),
    ("$text_insert", "{ cstr_insert(v_t, v_at, v_c.encode_utf8(&mut [0; 4])) }"),
    ("str.remove", "{ cstr_remove(v_self, v_at) }"),
    ("str.truncate", "{ cstr_truncate(v_self, v_at) }"),
    ("str.remove.where", "{ v_self.retain(|c| !v_f(c)) }"),
    ("$ascii_push", "{ v_t.0.push(v_c as u8) }"),
    ("$ascii_text", "{ v_t.s() }"),
    ("$letter", "{ v_c }"),
    ("$ascii_letter", "{ v_c.is_ascii().then_some(v_c) }"),
    ("ascii.get", "{ usize::try_from(CWhole::c_wide(v_n)).ok().and_then(|n| v_self.0.get(n)).map(|b| *b as char) }"),
    ("$ascii_cut", "{ cbounds(v_r, v_t.len()).map(|(a, b)| CARef(&v_t.0[a..b])) }"),
    ("str.remove.range", "{ let __r = v_r; cstr_drain(v_self, __r) }"),
    ("str.replace.range", "{ let __r = v_r; cstr_splice(v_self, __r, v_text) }"),
    ("ascii.len", "{ v_self.len() }"),
    ("ascii.has?", "{ v_self.s().contains(v_part.s()) }"),
    ("ascii.starts?", "{ v_self.s().starts_with(v_part.s()) }"),
    ("ascii.ends?", "{ v_self.s().ends_with(v_part.s()) }"),
    ("ascii.find", "{ v_self.s().find(v_part.s()) }"),
    ("ascii.find.last", "{ v_self.s().rfind(v_part.s()) }"),
    ("ascii.find.all", "{ v_self.s().match_indices(v_part.s()).map(|(i, _)| i) }"),
    ("ascii.iter.positions", "{ v_self.s().char_indices() }"),
    ("ascii.bytes", "{ v_self.s().bytes() }"),
    ("$ascii_trim_start", "{ ca(v_t.s().trim_start_matches(v_c)) }"),
    ("$ascii_trim_end", "{ ca(v_t.s().trim_end_matches(v_c)) }"),
    ("ascii.trim", "{ ca(v_self.s().trim()) }"),
    ("ascii.trim.start", "{ ca(v_self.s().trim_start()) }"),
    ("ascii.trim.end", "{ ca(v_self.s().trim_end()) }"),
    ("ascii.cut.prefix", "{ v_self.s().strip_prefix(v_part.s()).map(ca) }"),
    ("ascii.cut.suffix", "{ v_self.s().strip_suffix(v_part.s()).map(ca) }"),
    ("ascii.split", "{ v_self.s().split(v_sep.s()).map(ca) }"),
    ("ascii.split.words", "{ v_self.s().split_whitespace().map(ca) }"),
    ("ascii.split.lines", "{ v_self.s().lines().map(ca) }"),
    ("ascii.split.keep", "{ v_self.s().split_inclusive(v_sep.s()).map(ca) }"),
    ("ascii.split.backwards", "{ v_self.s().rsplit(v_sep.s()).map(ca) }"),
    ("ascii.split.up_to", "{ v_self.s().splitn(v_n, v_sep.s()).map(ca) }"),
    ("ascii.split.up_to_last", "{ v_self.s().rsplitn(v_n, v_sep.s()).map(ca) }"),
    ("ascii.split.last_once", "{ v_self.s().rsplit_once(v_sep.s()).map(|(a, b)| (ca(a), ca(b))) }"),
    ("ascii.split.once", "{ v_self.s().split_once(v_sep.s()).map(|(a, b)| (ca(a), ca(b))) }"),
    ("ascii.split.at", "{ usize::try_from(CWhole::c_wide(v_at)).ok().and_then(|i| v_self.s().split_at_checked(i)).map(|(a, b)| (ca(a), ca(b))) }"),
    ("ascii.replace", "{ cown(v_self.s().replace(v_old.s(), v_new.s())) }"),
    ("ascii.replace.first", "{ cown(v_self.s().replacen(v_old.s(), v_new.s(), 1)) }"),
    ("ascii.repeat", "{ cown(v_self.s().repeat(v_n)) }"),
    ("ascii.escape", "{ cown(v_self.s().escape_debug().to_string()) }"),
    ("ascii.to.upper", "{ cown(v_self.s().to_uppercase()) }"),
    ("ascii.to.lower", "{ cown(v_self.s().to_lowercase()) }"),
    ("ascii.to.alphanumeric", "{ cown(v_self.s().chars().filter(|c| c.is_alphanumeric()).collect()) }"),
    ("ascii.push", "{ v_self.0.extend_from_slice(v_text.0) }"),
    ("ascii.reverse", "{ v_self.0.reverse() }"),
    ("ascii.pop", "{ v_self.0.pop().map(|b| b as char) }"),
    ("ascii.clear", "{ v_self.0.clear() }"),
    ("ascii.insert", "{ if v_at > v_self.0.len() { return Err(COutOfRange); } v_self.0.splice(v_at..v_at, v_text.0.iter().copied()); Ok(()) }"),
    ("ascii.remove", "{ if v_at < v_self.0.len() { Ok(v_self.0.remove(v_at) as char) } else { Err(COutOfRange) } }"),
    ("ascii.truncate", "{ if v_at > v_self.0.len() { return Err(COutOfRange); } v_self.0.truncate(v_at); Ok(()) }"),
    ("ascii.remove.range", "{ let (a, b) = cbounds(v_r, v_self.0.len()).ok_or(COutOfRange)?; Ok(CAscii(v_self.0.drain(a..b).collect())) }"),
    ("ascii.replace.range", "{ let (a, b) = cbounds(v_r, v_self.0.len()).ok_or(COutOfRange)?; v_self.0.splice(a..b, v_text.0.iter().copied()); Ok(()) }"),
    ("ascii.remove.where", "{ v_self.0.retain(|b| !v_f(*b as char)) }"),
    ("$ascii_insert", "{ cinsert(&mut v_t.0, v_at, v_c as u8) }"),
    ("char.to.upper", "{ let mut __u = v_self.to_uppercase(); match (__u.next(), __u.next()) { (Some(__c), None) => __c, _ => v_self } }"),
    ("char.to.lower", "{ let mut __u = v_self.to_lowercase(); match (__u.next(), __u.next()) { (Some(__c), None) => __c, _ => v_self } }"),
    ("achar.to.upper", "{ v_self.to_ascii_uppercase() }"),
    ("achar.to.lower", "{ v_self.to_ascii_lowercase() }"),
    ("char.letter?", "{ v_self.is_alphabetic() }"),
    ("char.digit?", "{ v_self.is_ascii_digit() }"),
    ("char.alphanumeric?", "{ v_self.is_alphanumeric() }"),
    ("char.upper?", "{ v_self.is_uppercase() }"),
    ("char.lower?", "{ v_self.is_lowercase() }"),
    ("char.space?", "{ v_self.is_whitespace() }"),
    ("char.ascii?", "{ v_self.is_ascii() }"),
    ("char.control?", "{ v_self.is_control() }"),
    ("char.punctuation?", "{ v_self.is_ascii_punctuation() }"),
    ("char.hex?", "{ v_self.is_ascii_hexdigit() }"),
    ("char.digit", "{ if (2..=36).contains(&v_base) { v_self.to_digit(v_base).map(|d| d as i32) } else { None } }"),
    ("[.len", "(v_self).len()"),
    ("[.len.signed", "((v_self).len() as isize)"),
    ("[.empty?", "(v_self).is_empty()"),
    ("[.first", "(v_self)[..].first().map(|__x| look!(__x))"),
    ("[.last", "(v_self)[..].last().map(|__x| look!(__x))"),
    ("[.first.&mut", "(v_mut)[..].first_mut()"),
    ("[.last.&mut", "(v_mut)[..].last_mut()"),
    ("[.reverse", "v_place.reverse()"),
    ("[.iter", "own_self"),
    ("[.iter.&mut", "(v_mut)[..].iter_mut()"),
    ("$Iter.iter", "v_held"),
    ("$Iter.iter.&", "v_held"),
    // A position that is no `usize` (a negative one) becomes the biggest, which no list has.
    ("[.pick", "clazy(rust!(CPick.of)(&(v_self)[..], v_at.map(|__i| usize::try_from(__i).unwrap_or(usize::MAX))), rust!(CPick.next)).map(|__o| __o.map(|__x| look!(__x)))"),
    ("[.pick.sure", "clazy(rust!(CPick.of)(&(v_self)[..], v_at.map(|__i| usize::try_from(__i).unwrap_or(usize::MAX))), rust!(CPick.next)).map(|__o| { let __x = __o.copen(); look!(__x) })"),
    ("[.pick.until_end", "clazy(rust!(CPick.of)(&(v_self)[..], v_at.map(|__i| usize::try_from(__i).unwrap_or(usize::MAX))), rust!(CPick.next)).map_while(|__o| __o).map(|__x| look!(__x))"),
    ("[.join", "(v_self)[..].join(v_sep)"),
    ("[.join<&str>", "(v_self).iter().map(AsRef::<str>::as_ref).collect::<Vec<&str>>().join(v_sep)"),
    ("[.join<char>", "{ let mut __t = String::new(); for (__i, __c) in (v_self).iter().enumerate() { if __i > 0 { __t.push_str(v_sep); } __t.push(*__c); } __t }"),
    ("[.join<achar>", "{ let mut __t = String::new(); for (__i, __c) in (v_self).iter().enumerate() { if __i > 0 { __t.push_str(v_sep.s()); } __t.push(*__c); } cown(__t) }"),
    ("[.join<ascii>", "cown((v_self).iter().map(|__a| __a.s()).collect::<Vec<&str>>().join(v_sep.s()))"),
    ("[.join<&ascii>", "cown((v_self).iter().map(|__a| __a.s()).collect::<Vec<&str>>().join(v_sep.s()))"),
    ("Vec.insert", "{ let (__i, __x) = (v_i, v_x); cinsert(v_mut, __i, __x) }"),
    ("Vec.push.all", "v_place.extend(own_items)"),
    ("$order", "{ c_order(v_a, v_b) }"),
    ("$before", "{ c_before(v_a, v_b) }"),
    ("$wrapped", "{ CWhole::c_wide(v_i).rem_euclid(v_n as i128) as usize }"),
    ("$capped", "{ CWhole::c_wide(v_i).clamp(0, v_n as i128 - 1) as usize }"),
    ("$moved", "{ let __to = CWhole::c_wide(v_by).saturating_add(v_from as i128); if __to >= 0 && __to < v_n as i128 { Some(__to as usize) } else { None } }"),
    ("$vec_room", "{ Vec::with_capacity(v_n) }"),
    ("[.get<Span>", "{ let __l = &(v_self)[..]; cbounds(v_r, __l.len()).map(|(__a, __b)| &__l[__a..__b]) }"),
    ("[.get", "(v_self)[..].get(v_i).map(|__x| look!(__x))"),
    ("[.get.&mut<Span>", "{ let __l = &mut (v_mut)[..]; cbounds(v_r, __l.len()).map(|(__a, __b)| &mut __l[__a..__b]) }"),
    ("[.get.&mut", "{ let __i = v_i; (v_mut)[..].get_mut(__i) }"),
    ("Vec.remove", "v_place.cremove(v_i)"),
    // Any whole number is a position here: one before the start goes around, or stops at the first item.
    ("[.get.wrapping", "(v_self).cget_wrapping(CWhole::c_wide(v_i)).map(|__x| look!(__x))"),
    ("[.get.capped", "(v_self).cget_capped(CWhole::c_wide(v_i)).map(|__x| look!(__x))"),
    // One order for all of them: `c_order` in the output. `stable?` is read and not used: the sort is always stable.
    ("[.sort", "{ let __desc: bool = v_desc?; let _: bool = v_stable?; let __v: &mut [_] = &mut (v_mut)[..]; if __desc { __v.reverse(); } c_sort(__v); if __desc { __v.reverse(); } }"),
    ("[.sort~", "{ let __desc: bool = v_desc?; let _: bool = v_stable?; let mut __s = (v_self)[..].to_vec(); if __desc { __s.reverse(); } c_sort(&mut __s); if __desc { __s.reverse(); } __s }"),
    ("[.sort.nth", "{ let __k: usize = v_k; let __v: &mut [_] = &mut (v_mut)[..]; c_nth(__v, __k); let __v: &[_] = __v; __v.get(__k).map(|__x| look!(__x)) }"),
    ("[.sort.nth.by", "{ let __k: usize = v_k; let __v: &mut [_] = &mut (v_mut)[..]; cstar_rt::nth_by(__v, __k, a_before); let __v: &[_] = __v; __v.get(__k).map(|__x| look!(__x)) }"),
    ("[.sort.nth.by_key", "{ let __k: usize = v_k; let __desc: bool = v_desc?; let __v: &mut [_] = &mut (v_mut)[..]; cstar_rt::nth_by(__v, __k, |__a, __b| if __desc { c_before(&apply!(key, __b), &apply!(key, __a)) } else { c_before(&apply!(key, __a), &apply!(key, __b)) }); let __v: &[_] = __v; __v.get(__k).map(|__x| look!(__x)) }"),
    ("[.max", "(v_self)[..].iter().max_by(|__a, __b| c_order(*__a, *__b)).map(|__x| look!(__x))"),
    ("[.min", "(v_self)[..].iter().min_by(|__a, __b| c_order(*__a, *__b)).map(|__x| look!(__x))"),
    ("[.max.index", "(v_self)[..].iter().enumerate().max_by(|__a, __b| c_order(__a.1, __b.1)).map(|__x| __x.0)"),
    ("[.min.index", "(v_self)[..].iter().enumerate().min_by(|__a, __b| c_order(__a.1, __b.1)).map(|__x| __x.0)"),
    ("[.sort.by", "{ let _: bool = v_stable?; cstar_rt::merge_sort_by(&mut (v_mut)[..], a_before) }"),
    ("[.sort.by~", "{ let _: bool = v_stable?; let mut __s = (v_self)[..].to_vec(); cstar_rt::merge_sort_by(&mut __s, a_before); __s }"),
    ("[.sort.by_key", "{ let __desc: bool = v_desc?; let _: bool = v_stable?; cstar_rt::merge_sort(&mut (v_mut)[..], |__a, __b| if __desc { c_before(&apply!(key, __b), &apply!(key, __a)) } else { c_before(&apply!(key, __a), &apply!(key, __b)) }) }"),
    ("[.sort.by_key~", "{ let __desc: bool = v_desc?; let _: bool = v_stable?; let mut __s = (v_self)[..].to_vec(); cstar_rt::merge_sort(&mut __s, |__a, __b| if __desc { c_before(&apply!(key, __b), &apply!(key, __a)) } else { c_before(&apply!(key, __a), &apply!(key, __b)) }); __s }"),
    ("Vec.dedup.by_key", "v_place.dedup_by(|__a, __b| { let (__a, __b): (&_, &_) = (__a, __b); apply!(key, __a) == apply!(key, __b) })"),
    ("[.find.binary", "{ let __key = v_x; (v_self)[..].binary_search_by(|__i| c_order(&look!(__i), &__key)).ok() }"),
    ("[.find.binary.first", "cbin_first(&(v_self)[..], a_f).map(|__x| look!(__x))"),
    ("[.find.binary.last", "cbin_last(&(v_self)[..], a_f).map(|__x| look!(__x))"),
    ("[.find.binary.split", "cbin_split(&(v_self)[..], a_f)"),
    ("Vec.remove.range", "{ let __r = v_r; cdrain(v_mut, __r) }"),
    ("Vec.replace.range", "{ let __r = v_r; let __new = v_items; csplice(v_mut, __r, &(__new)[..]) }"),
    // `v_kept`: only for a lazy list, and the list itself, not a copy of it. `v_peek`: one that `peekable` made.
    ("$Iter.next", "v_kept.next()"),
    ("$Iter.peek", "v_peek.peek().map(|__v| look!(__v))"),
    ("$Iter.peek.&mut", "v_peek.peek_mut()"),
    ("$Iter.next.where", "v_peek.next_if(a_f)"),
    ("$Iter.peekable", "v_it.peekable()"),
    // `@list`: the items are collected first, and then it is the method of a list.
    ("$Iter.sort~", "@list"),
    ("$Iter.join", "@list"),
    ("$Iter.sort.by~", "@list"),
    ("$Iter.sort.by_key~", "@list"),
    ("$Iter.map", "v_it.map(v_f)"),
    ("$Iter.filter", "v_it.filter(a_f)"),
    // A line for some items has a row of its own when its Rust differs: `<Integer>` is `$Iter<T impl Integer>`.
    ("$Iter.sum", "{ let mut __t = <t_T as trait!(Zero)>::m_zero(); for __i in v_it { __t = __t.m_op_add(&__i); } __t }"),
    ("$Iter.sum<Integer>", "csum::<t_T, _>(v_it)"),
    ("$Iter.sum<Float>", "csum::<t_T, _>(v_it)"),
    ("$Iter.product", "{ let mut __t = <t_T as trait!(One)>::m_one(); for __i in v_it { __t = __t.m_op_mul(&__i); } __t }"),
    ("$Iter.product<Integer>", "cproduct::<t_T, _>(v_it)"),
    ("$Iter.product<Float>", "cproduct::<t_T, _>(v_it)"),
    ("$Iter.collect", "v_it.collect::<Vec<_>>()"),
    ("$Iter.collect<&T>", "v_it.copied().collect::<Vec<_>>()"),
    ("$Iter.max", "v_it.max_by(|__a, __b| c_order(__a, __b))"),
    ("$Iter.max<Integer>", "v_it.max()"),
    ("$Iter.max<&bool>", "v_it.copied().max()"),
    ("$Iter.min", "v_it.min_by(|__a, __b| c_order(__a, __b))"),
    ("$Iter.min<Integer>", "v_it.min()"),
    ("$Iter.min<&bool>", "v_it.copied().min()"),
    ("$Iter.copied", "v_it"),
    ("$Iter.copied<&T>", "v_it.copied()"),
    ("$Iter.cloned", "v_it.map(|__x| own!(__x))"),
    ("$Iter.flatten", "v_it.flatten()"),
    ("$Iter.flatten<&[T]>", "v_it.flatten().map(|__x| look!(__x))"),
    ("$Iter.unzip", "v_it.unzip::<_, _, Vec<_>, Vec<_>>()"),
    ("$Iter.unzip<&(A, B)>", "v_it.cloned().unzip::<_, _, Vec<_>, Vec<_>>()"),
    ("$Iter.collect.all", "v_it.collect::<Option<Vec<_>>>()"),
    ("$Iter.collect.all<Result<T, E>>", "v_it.collect::<Result<Vec<_>, _>>()"),
    ("$Iter.collect.all<&Option<T>>", "v_it.cloned().collect::<Option<Vec<_>>>()"),
    ("$Iter.collect.all<&Result<T, E>>", "v_it.cloned().collect::<Result<Vec<_>, _>>()"),
    ("$Iter.fold.all", "v_it.try_fold(v_start, v_f)"),
    ("$Iter.scan", "clazy(rust!(CScan.of)(v_it, v_start, kept_step), rust!(CScan.next))"),
    ("$Iter.pairs", "clazy(rust!(CCombos.of)(v_it.collect::<Vec<_>>(), 2), rust!(CCombos.next)).map(|__v| (__v[0], __v[1]))"),
    ("$Iter.combinations", "clazy(rust!(CCombos.of)(v_it.collect::<Vec<_>>(), v_n), rust!(CCombos.next))"),
    ("$Iter.permutations", "clazy(rust!(CPerms.of)(v_it.collect::<Vec<_>>()), rust!(CPerms.next))"),
    ("$Iter.counts", "{ let mut __m = std::collections::HashMap::new(); for __x in v_it { *__m.entry(own!(__x)).or_insert(0i32) += 1; } rust!(Map.op_pairs)(__m.into_iter()) }"),
    ("$Iter.group.by_key", "rust!(Map.op_pairs)(cgroup(v_it, owned_f, |__x| own!(__x)).into_iter())"),
    ("$Iter.find.binary.first", "at_it.first(a_f)"),
    ("$Iter.find.binary.last", "at_it.last(a_f)"),
    ("$Iter.find.binary.split", "at_it.split(a_f)"),
    // `~at`: the same thing by position, for `find.binary`, for `rev` and for a variable that they ask (`CAt` in the writer).
    ("$Iter.map~at", "at_it.map(v_f)"),
    ("$Iter.step~at", "at_it.step(v_n)"),
    ("$Iter.take~at", "at_it.take(v_n)"),
    ("$Iter.skip~at", "at_it.skip(v_n)"),
    ("$Iter.rev~at", "at_it.turned()"),
    ("$Iter.iter~at", "at_it"),
    ("$Iter.iter.&~at", "at_it"),
    ("[.iter~at", "cat_own(own_self)"),
    ("[.iter.&mut~at", "cat_own((v_mut)[..].iter_mut())"),
    ("$Iter.zip", "v_it.zip(v_other)"),
    ("$Iter.chain", "v_it.chain(v_other)"),
    ("$Iter.rev", "v_back.rev()"),
    // `~place`: for what gives its items by position, but whose Rust loop cannot be walked from the back.
    ("$Iter.rev~place", "at_it.back()"),
    ("$Iter.find", "v_it.find(a_f)"),
    ("$Iter.first", "v_it.into_iter().next()"),
    ("$Iter.last", "v_it.last()"),
    ("$Iter.find<&T>", "v_it.find(a_f).copied()"),
    ("$Iter.first<&T>", "v_it.into_iter().next().copied()"),
    ("$Iter.last<&T>", "v_it.last().copied()"),
    ("$Iter.find<&B>", "v_it.find(a_f)"),
    ("$Iter.first<&B>", "v_it.into_iter().next()"),
    ("$Iter.last<&B>", "v_it.last()"),
    ("$Iter.has?", "{ match v_item { __w => v_it.any(|__x| __x == __w) } }"),
    ("$Iter.has?<&T>", "{ match v_item { __w => v_it.any(|__x| *__x == *__w) } }"),
    ("$Iter.cycle", "v_again.cycle()"),
    ("$Iter.map.flat", "v_it.map(v_f).flat_map(l_f)"),
    ("$Iter.find.last", "clast(v_it, a_f)"),
    ("$Iter.find.last~back", "v_it.rfind(a_f)"),
    ("$Iter.find.last_index", "clast_index(v_it, v_f)"),
    ("$Iter.find.last_index~exact", "v_it.rposition(v_f)"),
    ("$Iter.sorted?", "v_it.is_sorted_by(|__a, __b| c_order(__a, __b).is_le())"),
    ("$Iter.sorted?.by_key", "v_it.map(v_f).is_sorted_by(|__a, __b| c_order(__a, __b).is_le())"),
    ("$Iter.sorted?.by", "csorted_by(v_it, a_before)"),
    ("$Iter.min.by_key", "cmin_key(v_it, k_f)"),
    ("$Iter.max.by_key", "cmax_key(v_it, k_f)"),
    ("$Iter.min.by", "cmin_by(v_it, a_before)"),
    ("$Iter.max.by", "cmax_by(v_it, a_before)"),
    ("$Iter.cmp", "corder_of(v_it, v_other)"),
    ("$Iter.cmp<&T>", "corder_of(v_it.copied(), v_other)"),
    ("$Iter.equals", "v_it.eq(v_other)"),
    ("$Iter.cmp<&B>", "corder_of(v_it, v_other)"),
    ("$Iter.equals<&B>", "v_it.eq(v_other)"),
    ("$Iter.equals<&T>", "v_it.copied().eq(v_other)"),
    ("$Iter.fold", "v_it.fold(v_start, v_f)"),
    ("$Iter.any?", "v_it.any(v_f)"),
    ("$Iter.all?", "v_it.all(v_f)"),
    ("$Iter.take", "v_it.take(v_n)"),
    ("$Iter.skip", "v_it.skip(v_n)"),
    ("$Iter.step", "cstep(v_it, v_n)"),
    ("$Iter.enumerate", "v_it.enumerate()"),
    ("$Iter.count", "ccount_all(v_it)"),
    ("$Iter.nth", "v_it.nth(v_n)"),
    ("$Iter.reduce", "v_it.reduce(v_f)"),
    ("$Iter.map.some", "v_it.filter_map(v_f)"),
    ("$Iter.map_while", "v_it.map_while(v_f)"),
    ("$Iter.find.map", "v_it.find_map(v_f)"),
    ("$Iter.find.index", "v_it.position(v_f)"),
    ("$Iter.take_while", "v_it.take_while(a_f)"),
    ("$Iter.skip_while", "v_it.skip_while(a_f)"),
    ("$Iter.inspect", "v_it.inspect(a_f)"),
    ("$Iter.filter.split", "csplit(v_it, a_f)"),
    ("[.has?", "CSought::within(&(v_item), &(v_self)[..])"),
    ("Vec.push", "v_place.push(v_value)"),
    ("Vec.pop", "v_place.pop()"),
    ("[.fill", "{ let __x = v_value; v_place.fill(__x) }"),
    ("[.fill.with", "v_place.fill_with(v_f)"),
    ("[.repeat", "crepeat(&(v_self)[..], ((v_n) as usize))"),
    ("[.split.first", "(v_self)[..].split_first().map(|(__a, __r)| (look!(__a), __r))"),
    ("[.split.last", "(v_self)[..].split_last().map(|(__a, __r)| (look!(__a), __r))"),
    ("[.split.first.&mut", "(v_mut)[..].split_first_mut()"),
    ("[.split.last.&mut", "(v_mut)[..].split_last_mut()"),
    // A size of 0 gives nothing, where Rust panics.
    ("[.windows", "cparts::windows(&(v_self)[..], v_n)"),
    ("[.chunks", "cparts::chunks(&(v_self)[..], v_n)"),
    ("[.chunks.exact", "cparts::chunks_exact(&(v_self)[..], v_n)"),
    ("[.chunks.from_end", "cparts::rchunks(&(v_self)[..], v_n)"),
    ("[.chunks.&mut", "{ let __n = v_n; (v_mut)[..].chunks_mut(__n.max(1)).take(if __n == 0 { 0 } else { usize::MAX }) }"),
    ("[.chunks.by", "(v_self)[..].chunk_by(a_f)"),
    ("[.split", "(v_self)[..].split(a_f)"),
    // The arguments are worked out first, so they may use the list (`v.swap(0, v.len() - 1)`).
    ("[.swap", "{ let (__a, __b) = (v_i, v_j); cswap(v_mut, __a, __b) }"),
    // `rotate_right` with the rest of the division, so a negative `k` goes left and any `k` works.
    ("[.rotate", "{ let __k = (v_k) as i128; let __v = v_mut; let __n = __v.len() as i128; if __n > 0 { __v.rotate_right(__k.rem_euclid(__n) as usize); } }"),
    ("[.split.at", "(v_self)[..].split_at_checked(v_i)"),
    ("[.split.at.&mut", "{ let __i = v_i; (v_mut)[..].split_at_mut_checked(__i) }"),
    ("[.get.both.&mut", "{ let (__i, __j) = (v_i, v_j); (v_mut)[..].get_disjoint_mut([__i, __j]).ok().map(|[__a, __b]| (__a, __b)) }"),
    // The other list is worked out first, so it may be the list itself.
    ("[.fill.from", "{ let __from = &(v_from)[..]; cfill_from(v_mut, __from) }"),
    ("[.starts?", "(v_self)[..].starts_with(&(v_part)[..])"),
    ("[.ends?", "(v_self)[..].ends_with(&(v_part)[..])"),
    ("[.cut.prefix", "(v_self)[..].strip_prefix(&(v_part)[..])"),
    ("[.cut.suffix", "(v_self)[..].strip_suffix(&(v_part)[..])"),
    // `rotate_right` with the rest of the division, so a negative `k` goes left and any `k` works.
    ("[.rotate~", "{ let __k = (v_k) as i128; let mut __v = (v_self)[..].to_vec(); let __n = __v.len() as i128; if __n > 0 { __v.rotate_right(__k.rem_euclid(__n) as usize); } __v }"),
    // The first of each item, in the old order.
    ("[.unique~key", "cunique(&(v_self)[..])"),
    ("[.unique", "{ let mut __out = Vec::new(); for __x in (v_self)[..].iter() { if !__out.contains(__x) { __out.push(__x.clone()); } } __out }"),
    ("[.to.str.or_replace", "String::from_utf8_lossy(&(v_self)[..]).into_owned()"),
    ("Vec.dedup", "v_place.dedup()"),
    ("Vec.remove.swap", "{ let __i = v_i; let __v = v_mut; if __i < __v.len() { Some(__v.swap_remove(__i)) } else { None } }"),
    ("Vec.split.off", "{ let __i = v_i; let __v = v_mut; if __i <= __v.len() { Some(__v.split_off(__i)) } else { None } }"),
    ("Vec.pop.where", "v_place.pop_if(a_f)"),
    ("Vec.remove.where", "v_place.retain_mut(cnot::<t_T, _>(a_f))"),
    ("Vec.clear", "v_place.clear()"),
    ("Vec.truncate", "{ let __n = ((v_n) as usize); v_place.truncate(__n) }"),
    ("Vec.reserve", "{ let __n = ((v_n) as usize); v_place.reserve(__n) }"),
    ("Vec.resize", "{ let (__n, __x) = (((v_n) as usize), v_value); v_place.resize(__n, __x) }"),
    ("Vec.resize.with", "{ let __n = ((v_n) as usize); v_place.resize_with(__n, v_f) }"),
    ("$Unwrap.unwrap", "v_self.copen()"),
    ("$Unwrap.unwrap/1", "v_self.cexpect(v_why)"),
    ("Result.unwrap", "v_self.copen()"),
    ("Result.unwrap/1", "v_self.cexpect(v_why)"),
    ("Result.to.option", "v_self.ok()"),
    ("Option.copy", "v_self"),
    ("Option.copy<Option<&T>>", "v_self.copied()"),
    ("Option.copy<Option<&mut T>>", "v_self.copied()"),
    // `v` in a fixed map is the second type, so `look2!`.
    ("$FixedMap.len", "v_self.len()"),
    ("$FixedMap.empty?", "v_self.is_empty()"),
    ("$FixedMap.has?", "v_self.cfhas(&|__k| *__k == v_key)"),
    ("$FixedMap.get", "v_self.cfget(&|__k| *__k == v_key).map(|__v| look2!(__v))"),
    ("$FixedMap.get.&mut", "v_place.cfget_mut(&|__k| *__k == v_key)"),
    ("$FixedMap.keys", "(v_self).cpairs().iter().map(|(__k, _)| *__k)"),
    ("$FixedMap.values", "(v_self).cpairs().iter().map(|(_, __v)| look2!(__v))"),
    ("$FixedMap.iter", "(v_self).cpairs().iter().map(|(__k, __v)| (*__k, look2!(__v)))"),
    ("$Range.inclusive.start?", "!(v_self).after"),
    ("$Range.inclusive.end?", "(v_self).inclusive"),
    ("$RangeTo.inclusive.end?", "(v_self).inclusive"),
    ("$RangeFrom.inclusive.start?", "!(v_self).after"),
    ("$Range.has?", "{ let (__r, __x) = (v_self, v_item); (__r.start < __x || !__r.after && __r.start == __x) && (__x < __r.end || __r.inclusive && __x == __r.end) }"),
    ("$RangeTo.has?", "{ let (__r, __x) = (v_self, v_item); __x < __r.end || __r.inclusive && __x == __r.end }"),
    ("$RangeFrom.has?", "{ let (__r, __x) = (v_self, v_item); __r.start < __x || !__r.after && __r.start == __x }"),
    ("$FixedMap.to_spread", "(v_self).cpairs().iter().map(|(__k, __v)| (own!(__k), __v.clone())).collect::<Vec<_>>()"),
    ("$Ordering.reverse", "(v_self).reverse()"),
    ("$Ordering.then", "(v_self).then(v_other)"),
    ("$Ordering.then.with", "(v_self).then_with(v_f)"),
    ("$StrPos.byte", "(v_self).byte"),
    ("$StrPos.letter", "{ let __p = v_self; let __t: &str = v_text; __t.char_indices().take_while(|(__i, _)| *__i < __p.byte).count() }"),
    ("$Utf8Error.valid_up_to", "(v_self).0"),
    ("Option.filter", "v_self.filter(a_f)"),
    ("Option.get.&", "v_self.as_ref().map(|__v| look!(__v))"),
    ("Result.get.&", "v_self.as_ref().map(|__v| look!(__v)).map_err(|__e| look2!(__e))"),
    ("Option.take", "v_place.take()"),
    ("Option.replace", "v_place.replace(v_value)"),
    ("Option.or_insert", "v_place.get_or_insert(v_value)"),
    ("Option.or_insert_with", "v_place.get_or_insert_with(v_f)"),
    ("Option.get.&mut", "v_place.as_mut()"),
    ("Result.get.&mut", "v_place.as_mut()"),
    ("Hasher.Hasher", "{ CHasher::Own(std::collections::hash_map::DefaultHasher::new()) }"),
    ("Hasher.add", "{ std::hash::Hash::hash(v_value, v_self) }"),
    ("Hasher.finish", "{ std::hash::Hasher::finish(v_self) }"),
    ("Shared.Shared", "{ CShared(std::rc::Rc::new(std::cell::RefCell::new(v_value))) }"),
    ("Shared.share", "{ CShared(v_self.0.clone()) }"),
    ("Shared.weak", "{ CWeak(std::rc::Rc::downgrade(&v_self.0)) }"),
    ("Shared.look", "=?(v_self).0.try_borrow().ok()?as_deref()"),
    ("Shared.look#1", "=(&*(v_self).c_look())"),
    ("Shared.edit", "=?(v_self).0.try_borrow_mut().ok()?as_deref_mut()"),
    ("Shared.edit#1", "=(&mut *(v_self).c_edit())"),
    ("Weak.Weak", "{ CWeak(std::rc::Weak::new()) }"),
    ("Weak.open", "{ v_self.0.upgrade().map(CShared) }"),
    ("$range_reach", "{ let __r = v_range; __r.start.c_reach(__r.end, __r.inclusive).and_then(|far| far.checked_sub(__r.after as u64)) }"),
    ("$range_at", "{ let __r = v_range; __r.start.c_far(v_far + __r.after as u64) }"),
    ("$float_after", "{ let (__r, __x) = (v_range, v_x); if __r.after && __x == __r.start && __r.start < __r.end { __x.next_up() } else { __x } }"),
    ("$same_object", "{ std::ptr::eq(v_a, v_b) }"),
    ("$same_text", "{ std::ptr::eq(v_a, v_b) }"),
    ("replace", "{ std::mem::replace(v_place, v_value) }"),
    ("todo", "{ if v_why.is_empty() { todo!() } else { todo!(\"{}\", v_why) } }"),
    ("panic", "{ panic!(\"{}\", v_why) }"),
    // Reading (src/std/read.cst).
    ("read.$value", "{ C_IN.with(|input| cread_in(&mut input.borrow_mut())) }"),
    ("read.$many", "{ C_IN.with(|input| cread_many_in(&mut input.borrow_mut(), v_n)) }"),
    ("read.$line", "{ cread_line() }"),
    ("read.$ask", "{ cread_line_ask(v_question) }"),
    ("read.$all", "{ C_IN.with(|input| cread_all_in(&mut input.borrow_mut())) }"),
    ("read.lines", "=cread_lines()"),
    ("Reader.Reader", "{ CIn::text(v_text) }"),
    ("Reader.Reader#1", "{ CIn::file(v_file.0) }"),
    ("Reader.$value", "{ cread_in(v_self) }"),
    ("Reader.$many", "{ cread_many_in(v_self, v_n) }"),
    ("Reader.$line", "{ cread_line_in(v_self) }"),
    ("Reader.$all", "{ cread_all_in(v_self) }"),
    ("Reader.read.lines", "=cread_lines_in(v_self)"),
    // `file!(v_p)`: a text literal, the path of a file that is there while compiling.
    ("std.files.file.embed", "=String::from(include_str!(file!(v_p)))"),
    ("std.random.arbitrary", "{ carbitrary() }"),
    ("size_of", "{ std::mem::size_of::<P_T>() }"),
    ("std.iter.repeat", "=std::iter::repeat(v_value)"),
    ("std.iter.successors", "=std::iter::successors(Some(v_first), v_f)"),
    ("std.iter.from_fn", "=std::iter::from_fn(v_f)"),
    ("std.thread.thread.spawn", "={ cflush(); std::thread::spawn(v_f) }"),
    ("std.thread.thread.scope", "=std::thread::scope(v_f)"),
    ("std.thread.thread.count", "{ std::thread::available_parallelism().map_or(1, |n| n.get()) }"),
    ("std.thread.Scope.spawn", "=(v_self).spawn(v_f)"),
    ("std.thread.Job.join", "{ v_self.join().map_err(cpanic_text) }"),
    ("std.thread.ScopedJob.join", "{ v_self.join().map_err(cpanic_text) }"),
    ("std.thread.channel", "{ let (s, r) = std::sync::mpsc::channel(); (CSend::Free(s), CReceive(r.into())) }"),
    ("std.thread.channel#1", "{ let (s, r) = std::sync::mpsc::sync_channel(v_size); (CSend::Sized(s), CReceive(r.into())) }"),
    ("std.thread.Sender.send", "{ v_self.send(v_value) }"),
    ("std.thread.Receiver.next.next", "{ v_self.open().recv().ok() }"),
    ("std.thread.Receiver.next.now", "{ v_self.open().try_recv().ok() }"),
    ("std.thread.Receiver.wait_nanos", "{ v_self.open().recv_timeout(std::time::Duration::from_nanos(v_nanos)).ok() }"),
    ("std.thread.Receiver.iter.iter", "{ v_self.0.into_inner().unwrap_or_else(|e| e.into_inner()).into_iter() }"),
    // A lock that a panic left poisoned is taken anyway (spec issue 86).
    ("std.thread.Lock.Lock", "{ std::sync::RwLock::new(v_value) }"),
    ("std.thread.Lock.look", "=(&*(v_self).read().unwrap_or_else(|e| e.into_inner()))"),
    ("std.thread.Lock.edit", "=(&mut *(v_self).write().unwrap_or_else(|e| e.into_inner()))"),
    ("std.thread.Atomic.Atomic", "{ CAtomic(CAtom::cell(v_value)) }"),
    ("std.thread.Atomic.get", "{ CAtom::get(&v_self.0) }"),
    ("std.thread.Atomic.set", "{ CAtom::set(&v_self.0, v_value) }"),
    ("std.thread.Atomic.swap", "{ CAtom::swap(&v_self.0, v_value) }"),
    ("std.thread.Atomic.update", "{ CAtom::update(&v_self.0, &mut |v| v_f(v)) }"),
    ("std.thread.Atomic.add", "{ CAtom::add(&v_self.0, v_value) }"),
    ("std.thread.Atomic.sub", "{ CAtom::sub(&v_self.0, v_value) }"),
    ("std.thread.Atomic.max", "{ CAtom::max(&v_self.0, v_value) }"),
    ("std.thread.Atomic.min", "{ CAtom::min(&v_self.0, v_value) }"),
    // The methods of numbers (src/std/core.cst). A row with `<Float>` is the one for decimals. `zero!(v_b)`: the only thing that
    // can go wrong is that this argument is 0.
    // `t_U`: the type that the call writes.
    ("$Num.to.round", "CCap::c_capped::<t_U>(v_self.round())"),
    ("$Num.to.floor", "CCap::c_capped::<t_U>(v_self.floor())"),
    ("$Num.to.ceil", "CCap::c_capped::<t_U>(v_self.ceil())"),
    ("$Num.to.capped", "CCap::c_capped::<t_U>(v_self)"),
    ("$Num.max", "CNumber::c_max(v_self, v_b)"),
    ("$Num.min", "CNumber::c_min(v_self, v_b)"),
    ("$Num.clamp", "CNumber::c_clamp(v_self, v_low, v_high)"),
    ("$Num.abs", "CNumber::c_abs(v_self)"),
    ("$Num.sign", "CNumber::c_sign(v_self)"),
    ("$Num.midpoint", "CNumber::c_midpoint(v_self, v_b)"),
    ("$Num.positive?", "CNumber::c_positive(v_self)"),
    ("$Num.negative?", "CNumber::c_negative(v_self)"),
    ("$Num.abs.diff", "CWhole::c_abs_diff(v_self, v_b)"),
    ("$Num.abs.diff<Float>", "CNumber::c_abs((v_self) - (v_b))"),
    ("$Num.equals", "((v_self) == (v_b))"),
    ("$Num.power", "CWhole::c_pow(v_self, v_n)"),
    ("$Num.power<Float>", "CPowerOf::c_raise(v_n, v_self)"),
    ("$Num.power.wrapping", "CWhole::c_pow_wrapping(v_self, v_n)"),
    ("$Num.power.checked", "CWhole::c_pow_checked(v_self, v_n)"),
    ("$Num.power.capped", "CWhole::c_pow_capped(v_self, v_n)"),
    ("$Num.div.capped", "CWhole::c_div_capped(v_self, zero!(v_b))"),
    ("$Num.div.wrapping", "CWhole::c_div_wrapping(v_self, zero!(v_b))"),
    ("$Num.rem.capped", "CWhole::c_rem_wrapping(v_self, zero!(v_b))"),
    ("$Num.rem.wrapping", "CWhole::c_rem_wrapping(v_self, zero!(v_b))"),
    ("$Num.rem.positive", "CWhole::c_rem_positive(v_self, zero!(v_m))"),
    ("$Num.div.floor", "CWhole::c_div_floor(v_self, zero!(v_b))"),
    ("$Num.div.ceil", "CWhole::c_div_ceil(v_self, zero!(v_b))"),
    ("$Num.next_multiple_of", "CWhole::c_next_multiple_of(v_self, v_b)"),
    ("$Num.multiple_of?", "CWhole::c_multiple_of(v_self, v_b)"),
    ("$Num.sqrt.floor", "CWhole::c_sqrt_floor(v_self)"),
    ("$Num.power_of_two?", "CWhole::c_power_of_two(v_self)"),
    ("$Num.next_power_of_two", "CWhole::c_next_power_of_two(v_self)"),
    ("$Num.log2", "(v_self).checked_ilog2().map(|v| v as i32)"),
    ("$Num.log10", "(v_self).checked_ilog10().map(|v| v as i32)"),
    ("$Num.log", "(v_self).checked_ilog(v_base).map(|v| v as i32)"),
    ("$Num.log<Float>", "(v_self).log(v_base)"),
    ("$Num.bit.on?", "CBits::on(v_self, CWhole::c_wide(v_i))"),
    ("$Num.bit.set~", "CBits::set(v_self, CWhole::c_wide(v_i))"),
    ("$Num.bit.clear~", "CBits::clear(v_self, CWhole::c_wide(v_i))"),
    ("$Num.bit.set", "{ let __i = CWhole::c_wide(v_i); let __b = v_mut; *__b = CBits::set(*__b, __i); }"),
    ("$Num.bit.clear", "{ let __i = CWhole::c_wide(v_i); let __b = v_mut; *__b = CBits::clear(*__b, __i); }"),
    ("$Num.bit.left", "CBits::left(v_self, CWhole::c_wide(v_n))"),
    ("$Num.bit.right", "CBits::right(v_self, CWhole::c_wide(v_n))"),
    ("$Num.bit.and", "CBits::and(v_self, v_b)"),
    ("$Num.bit.or", "CBits::or(v_self, v_b)"),
    ("$Num.bit.xor", "CBits::xor(v_self, v_b)"),
    ("$Num.bit.count", "CBits::count(v_self)"),
    ("$Num.bit.not", "(!(v_self))"),
    ("$Num.bit.leading_zeros", "((v_self).leading_zeros() as i32)"),
    ("$Num.bit.trailing_zeros", "((v_self).trailing_zeros() as i32)"),
    ("$Num.bit.leading_ones", "((v_self).leading_ones() as i32)"),
    ("$Num.bit.trailing_ones", "((v_self).trailing_ones() as i32)"),
    ("$Num.bit.highest", "CWhole::c_highest(v_self)"),
    ("$Num.bit.lowest", "CWhole::c_lowest(v_self)"),
    ("$Num.bit.width", "CWhole::c_width(v_self)"),
    ("$Num.bit.reverse", "(v_self).reverse_bits()"),
    ("$Num.bit.left.wrapping", "(v_self).rotate_left(CWhole::c_low(v_n))"),
    ("$Num.bit.right.wrapping", "(v_self).rotate_right(CWhole::c_low(v_n))"),
    ("$Num.add", "(v_self).checked_add(v_b)"),
    ("$Num.add.capped", "(v_self).saturating_add(v_b)"),
    ("$Num.add.wrapping", "(v_self).wrapping_add(v_b)"),
    ("$Num.sub", "(v_self).checked_sub(v_b)"),
    ("$Num.sub.capped", "(v_self).saturating_sub(v_b)"),
    ("$Num.sub.wrapping", "(v_self).wrapping_sub(v_b)"),
    ("$Num.mul", "(v_self).checked_mul(v_b)"),
    ("$Num.mul.capped", "(v_self).saturating_mul(v_b)"),
    ("$Num.mul.wrapping", "(v_self).wrapping_mul(v_b)"),
    ("$Num.div", "(v_self).checked_div(v_b)"),
    ("$Num.rem", "(v_self).checked_rem(v_b)"),
    ("$Num.neg", "(v_self).checked_neg()"),
    ("$Num.neg.wrapping", "(v_self).wrapping_neg()"),
    ("$Num.neg.capped", "CWhole::c_neg_capped(v_self)"),
    ("$Num.cmp", "CWhole::c_cmp(v_self, v_b)"),
    ("$Num.cmp<Float>", "c_order(&(v_self), &(v_b))"),
    ("$Num.cmp.total", "(v_self).total_cmp(&(v_b))"),
    ("$Num.sqrt", "(v_self).sqrt()"),
    ("$Num.cbrt", "(v_self).cbrt()"),
    ("$Num.exp", "(v_self).exp()"),
    ("$Num.ln", "(v_self).ln()"),
    ("$Num.sin", "(v_self).sin()"),
    ("$Num.cos", "(v_self).cos()"),
    ("$Num.tan", "(v_self).tan()"),
    ("$Num.asin", "(v_self).asin()"),
    ("$Num.acos", "(v_self).acos()"),
    ("$Num.atan", "(v_self).atan()"),
    ("$Num.sinh", "(v_self).sinh()"),
    ("$Num.cosh", "(v_self).cosh()"),
    ("$Num.tanh", "(v_self).tanh()"),
    ("$Num.round", "(v_self).round()"),
    ("$Num.floor", "(v_self).floor()"),
    ("$Num.ceil", "(v_self).ceil()"),
    ("$Num.trunc", "(v_self).trunc()"),
    ("$Num.fract", "(v_self).fract()"),
    ("$Num.log2<Float>", "(v_self).log2()"),
    ("$Num.log10<Float>", "(v_self).log10()"),
    ("$Num.hypot", "(v_self).hypot(v_b)"),
    ("$Num.atan2", "(v_self).atan2(v_x)"),
    ("$Num.copysign", "(v_self).copysign(v_b)"),
    ("$Num.mul_add", "(v_self).mul_add(v_a, v_b)"),
    ("$Num.to.degrees", "(v_self).to_degrees()"),
    ("$Num.to.radians", "(v_self).to_radians()"),
    ("$Num.nan?", "(v_self).is_nan()"),
    ("$Num.infinite?", "(v_self).is_infinite()"),
    ("$Num.finite?", "(v_self).is_finite()"),
    ("$Num.add<Float>", "((v_self) + (v_b))"),
    ("$Num.sub<Float>", "((v_self) - (v_b))"),
    ("$Num.mul<Float>", "((v_self) * (v_b))"),
    ("$Num.div<Float>", "((v_self) / (v_b))"),
    ("$Num.rem<Float>", "((v_self) % (v_b))"),
    ("$Num.neg<Float>", "(-(v_self))"),
    ("BTree.drop_where", "{ v_self.retain(|k, v| !v_f(k, &*v)) }"),
    ("BTree.drop_keys_where", "{ v_self.retain(|k, _| !v_f(k)) }"),
    ("BTree.remove_pair", "{ v_self.remove(v_key) }"),
    ("BTree.less", "{ v_self.lt(v_a, v_b) }"),
    ("BTree.get_two_mut", "{ let find = |key: &_| v_self.iter().position(|(k, _)| !v_self.lt(k, key) && !v_self.lt(key, k)); let (i, j) = match (find(v_a), find(v_b)) { (Some(i), Some(j)) if i != j => (i, j), _ => return None }; let (mut x, mut y) = (None, None); for (at, (_, v)) in v_self.iter_mut().into_iter().enumerate() { if at == i { x = Some(v); } else if at == j { y = Some(v); } } Some((x?, y?)) }"),
    ("BTree.between", "{ use std::ops::Bound; let lo = match v_lo { Some(k) => if v_after { Bound::Excluded(k) } else { Bound::Included(k) }, None => Bound::Unbounded }; let hi = match v_hi { Some(k) => if v_incl { Bound::Included(k) } else { Bound::Excluded(k) }, None => Bound::Unbounded }; v_self.range(lo, hi).collect() }"),
];

/// The types that std gives methods in a block (`src/std/core_blocks.cst`): the name of the block. `[` is the block `[T]` for every list.
pub fn block_owner(name: &str) -> bool {
    at_call(name) || TEXT_TYPES.contains(&name)
}

/// The types whose `native fn` is put at each call, because it depends on the type of the items. The others are functions.
pub fn at_call(name: &str) -> bool {
    matches!(name, "Vec" | "[" | "$Iter" | "$Num") || built_in_block(name).is_some()
}

/// The types of a `native type` line of std (`src/std/core_blocks.cst`). Each has rules of its own in the compiler, so each is a
/// `Head`. This is the only place that ties a name to one.
const TYPES: &[(&str, Head)] = &[
    ("Vec", Head::Vec),
    ("Option", Head::Optional),
    ("Result", Head::Result),
    ("Box", Head::Box),
    ("Range", Head::Range),
    ("RangeFrom", Head::RangeFrom),
    ("RangeTo", Head::RangeTo),
    ("RangeFull", Head::RangeFull),
    ("Iterator", Head::DynIter),
    ("FixedMap", Head::FixedMap(None)),
];

pub fn native_type(name: &str) -> Option<Head> {
    TYPES.iter().find(|(have, _)| *have == name).map(|(_, head)| *head)
}

/// The block of std for one built-in type, the type that `self` has in it, and the other blocks that serve a value of that type
/// too, so their names are taken as well. The `$` keeps the block apart from a class of the program with that name.
/// `$Unwrap<T>` is for every value with a good case: its lines get the `Option` of that value.
const BUILT_IN: &[(&str, &str)] = &[
    ("Option", "Option"),
    ("Result", "Result"),
    ("$Unwrap", "Option"),
    ("$FixedMap", "FixedMap"),
    ("$Range", "Range"),
    ("$RangeTo", "RangeTo"),
    ("$RangeFrom", "RangeFrom"),
    ("$Ordering", "Ordering"),
    ("$StrPos", "StrPos"),
    ("$Utf8Error", "Utf8Error"),
];

/// The blocks for tuples, one for each number of items.
pub const TUPLES: [&str; crate::types::TUPLE_MAX] = ["$Tuple1", "$Tuple2", "$Tuple3", "$Tuple4", "$Tuple5", "$Tuple6", "$Tuple7", "$Tuple8", "$Tuple9", "$Tuple10", "$Tuple11", "$Tuple12"];

pub fn tuple_block(items: usize) -> Option<&'static str> {
    TUPLES.get(items.checked_sub(1)?).copied()
}

/// How a message names a block: `(_, _)` for the one of a tuple with two items.
pub fn block_shown(name: &str) -> String {
    match TUPLES.iter().position(|have| *have == name) {
        Some(0) => "(_,)".to_string(),
        Some(at) => format!("({})", vec!["_"; at + 1].join(", ")),
        None => name.to_string(),
    }
}

/// The types with a block that std text has no `native type` for: the tuples.
pub fn tuple_types() -> impl Iterator<Item = (String, (Head, usize))> {
    TUPLES.iter().enumerate().map(|(at, name)| (name.to_string(), (Head::Tuple, at + 1)))
}

/// The type that `self` has in a block with this name. `$Num<T>` is for a value of type `T`, so it has no name.
pub fn block_self(name: &str) -> Option<&'static str> {
    match name {
        "[" => Some("["),
        "$Iter" => Some("impl $Iter"),
        "$Num" => Some(""),
        _ if TUPLES.contains(&name) => Some("("),
        _ => built_in_block(name).or_else(|| TYPES.iter().find(|(have, _)| *have == name).map(|(name, _)| *name)),
    }
}

/// The blocks of std that serve a value of this type. A block of the program cannot take a name of one of them.
pub fn blocks_for(name: &str) -> &'static [&'static str] {
    match name {
        "Vec" => &["Vec", "[", "$Iter"],
        "Option" | "Result" => &["Option", "Result", "$Unwrap"],
        "Range" => &["$Range", "$Iter"],
        "RangeTo" => &["$RangeTo"],
        "RangeFrom" => &["$RangeFrom", "$Iter"],
        "Iterator" => &["$Iter"],
        "FixedMap" => &["$FixedMap", "$Iter"],
        _ => &[],
    }
}

pub fn built_in_block(name: &str) -> Option<&'static str> {
    BUILT_IN.iter().find(|(block, _)| *block == name).map(|(_, ty)| *ty)
}

/// The block that has the methods of the type with this name. For most types it is the name itself.
pub fn block_of(name: &str) -> &str {
    BUILT_IN.iter().find(|(block, ty)| *ty == name && block.starts_with('$') && *block != "$Unwrap").map_or(name, |(block, _)| block)
}

/// The names of these blocks.
pub fn built_in_blocks() -> impl Iterator<Item = &'static str> {
    BUILT_IN.iter().map(|(block, _)| *block)
}

/// The types without type arguments that std gives methods (`src/std/core_text.cst`). A call of one is a call of a function
/// of a class, so a name may have several versions.
pub const TEXT_TYPES: &[&str] = &["str", "ascii", "char", "achar"];

pub fn has(name: &str) -> bool {
    body(name).is_some()
}

/// Does std have a line `name` for a number? The rows are known before the text of std is read.
pub fn number_line(name: &str) -> bool {
    has(&format!("$Num.{name}")) || has(&format!("$Num.{name}<Float>"))
}

/// The argument that this line divides by, when a 0 there is the only thing that can go wrong (`zero!(v_b)` in its row).
pub fn divides_by(name: &str) -> Option<&'static str> {
    body(name)?.split_once("zero!(v_").and_then(|(_, rest)| rest.split_once(')')).map(|(argument, _)| argument)
}

/// The argument that names a file, which this line reads while compiling (`file!(v_p)` in its row).
pub fn reads_file(name: &str) -> Option<&'static str> {
    body(name)?.split_once("file!(v_").and_then(|(_, rest)| rest.split_once(')')).map(|(argument, _)| argument)
}

/// Can a loop still be walked from the back after this method, and is its length still known? Rust's `DoubleEndedIterator` and
/// `ExactSizeIterator`, for the lines of `$Iter` and `[T]` that keep them.
pub fn keeps(name: &str) -> (bool, bool) {
    let row = body(&format!("$Iter.{name}")).unwrap_or_default();
    if matches!(row, "v_it" | "v_held") {
        return (true, true);
    }
    // The Rust adaptor that the row calls first.
    let adaptor = row.strip_prefix("v_it.").or_else(|| row.strip_prefix("v_back.")).and_then(|rest| rest.split('(').next()).unwrap_or_default();
    match adaptor {
        "map" | "rev" | "inspect" | "copied" | "cloned" => (true, true),
        "filter" | "filter_map" => (true, false),
        _ => (false, false),
    }
}

/// Does a line of this block have this name, or is it the first part of one (`to` of `to.result`)?
pub fn line_starts(block: &str, short: &str) -> bool {
    BODIES.iter().any(|(name, _)| name.strip_prefix(block).and_then(|rest| rest.strip_prefix('.')).and_then(|rest| rest.strip_prefix(short)).is_some_and(|rest| rest.is_empty() || rest.starts_with(['.', '<', '/', '~'])))
}

/// How many names at the end of `path` spell a line that is called with a written type: `x.to.round<i32>()`. Its row has the
/// word `t_U`, which stands for that type.
pub fn typed_line(path: &[String]) -> Option<usize> {
    static TYPED: std::sync::OnceLock<std::collections::HashSet<&'static str>> = std::sync::OnceLock::new();
    let typed = TYPED.get_or_init(|| BODIES.iter().filter(|(_, row)| row.contains("t_U")).filter_map(|(key, _)| key.split_once('.')).map(|(_, line)| line).collect());
    (1..=path.len()).find(|count| typed.contains(path[path.len() - count..].join(".").as_str()))
}

/// Does the Rust of this line need this word? `v_back`: a loop that can be walked from the back, `v_again`: one that can
/// start again.
pub fn needs(name: &str, word: &str) -> bool {
    body(name).is_some_and(|text| text.contains(word))
}

pub fn body(name: &str) -> Option<&'static str> {
    static ROWS: std::sync::OnceLock<std::collections::HashMap<&'static str, &'static str>> = std::sync::OnceLock::new();
    // The first row of a name counts.
    let rows = ROWS.get_or_init(|| BODIES.iter().rev().map(|(name, text)| (*name, *text)).collect());
    let row = |name: &str| rows.get(name).copied();
    let found = row(name).or_else(|| row(crate::own::std_plain(name)))?;
    match found.strip_prefix("syn ") {
        Some(real) => row(real),
        None => Some(found),
    }
}

/// The lines that give a value for every range that is not empty. With both ends written out, `!` cannot panic there
/// (library.md section 13), as `x / 5` cannot.
pub fn sure_range(name: &str) -> bool {
    matches!(name, "std.random.Rng.int" | "std.random.Rng64.int")
}

/// The Rust of a line that is put at each call (its row starts with `=`): it hands out a guard, or it runs a lambda once.
pub fn inline(name: &str) -> Option<&'static str> {
    body(name)?.strip_prefix('=')
}

/// A line that gives an `Option` of a guard: `=?GUARD?USE`. Rust drops the guard at the end of a statement, so a `var` keeps it
/// in a `let` of its own first.
pub fn guard(name: &str) -> Option<(&'static str, &'static str)> {
    inline(name)?.strip_prefix('?')?.split_once('?')
}

/// `(name of a `native trait` of std, what a type argument with that bound can do)`. The declarations are in
/// `src/std/core_traits.cst`. The writer turns each of these into its Rust bound (`ord` is `COrd`).
/// A name with `#` is the key under which the checker keeps the type argument of the trait: the calls `x^`, `x as T` and
/// `cast<T>(x)` ask for it.
const TRAITS: &[(&str, &str)] =
    &[("Copy", "copy"), ("Clone", "clone"), ("Equatable", "eq"), ("Comparable", "ord"), ("Key", "key"), ("Integer", "int"), ("Float", "float"), ("Span", "#Span"), ("Unwrap", "#Unwrap"), ("As", "#As"), ("Cast", "#Cast"), ("Iterator", "iter"), ("$Iter", "iter"), ("Drop", "drop"), ("Send", "send"), ("Sync", "sync"), ("$Atom", "atom"), ("$Read", "read"), ("$Made", "made"), ("$Number", "number")];

/// `(native trait, its method, a method of the first argument that does the same)`: every type with the trait has the method, also when its
/// `==` and the rest come for free. `x.hash(&mut h)` is `h.add(&x)`.
const FREE_CALLS: &[(&str, &str, &str)] = &[("Key", "hash", "add")];

pub fn free_call(method: &str) -> Option<(&'static str, &'static str)> {
    FREE_CALLS.iter().find(|(_, name, _)| *name == method).map(|(of, _, call)| (*of, *call))
}

/// A trait that only a class header can say: it is no bound of a type argument.
pub fn header_only(gives: &str) -> bool {
    gives == "drop"
}

/// A trait that only a built-in type has: a class cannot take it in its header.
pub fn built_in_only(gives: &str) -> bool {
    matches!(gives, "int" | "float" | "#Span" | "send" | "sync" | "atom" | "read" | "made" | "number")
}

/// The key of a trait whose type argument a call reads, if it is one.
pub fn trait_key(name: &str) -> Option<&'static str> {
    trait_gives(name).filter(|gives| gives.starts_with('#'))
}

/// `x^` names no target, so a type argument has `Unwrap` once. `x as T` names it, so `As<T>` may come many times.
pub fn key_once(key: &str) -> bool {
    matches!(key, "#Unwrap" | "#Span")
}

pub fn trait_gives(name: &str) -> Option<&'static str> {
    let name = crate::own::std_plain(name);
    TRAITS.iter().find(|(known, _)| *known == name).map(|(_, gives)| *gives)
}

/// `(C* name of a `native class`, its Rust type in the runtime crate)`.
/// What `print` shows of it stands in the crate: `cshow_native` in `rt/src/helpers.rs`. A new row needs a line there.
const CLASSES: &[(&str, &str)] = &[("BTree", "cstar_rt::Tree"), ("FileOut", "cstar_rt::FileOut"), ("LineReader", "cstar_rt::LineReader"), ("$Child", "std::process::Child"),
    ("Shared", "CShared"), ("Weak", "CWeak"), ("Reader", "CIn"), ("Hasher", "CHasher"),
    ("std.thread.Job", "std::thread::JoinHandle"), ("std.thread.ScopedJob", "std::thread::ScopedJoinHandle<'_, t_T>"), ("std.thread.Scope", "&std::thread::Scope<'_, '_>"),
    ("std.thread.Sender", "CSend"), ("std.thread.Receiver", "CReceive"), ("std.thread.Lock", "std::sync::RwLock"), ("std.thread.Atomic", "CAtomic"),
];

/// `(C* name of a `native class`, "send" or "sync", what it holds that keeps it)`, where the type arguments do not decide it. Empty: it has
/// that. "self": the class itself is what stays.
const CROSSES: &[(&str, &str, &str)] = &[
    ("std.thread.Receiver", "sync", "self"), ("std.thread.Lock", "sync", ""),
    ("Reader", "send", "self"), ("Reader", "sync", "self"),
    ("Shared", "send", "self"), ("Shared", "sync", "self"), ("Weak", "send", "self"), ("Weak", "sync", "self"),
    // A tree keeps the function that gives its order.
    ("BTree", "send", "a function"), ("BTree", "sync", "a function"),
];

pub fn crosses(name: &str, how: &str) -> Option<&'static str> {
    let name = crate::own::std_plain(name);
    CROSSES.iter().find(|(known, what, _)| *known == name && *what == how).map(|(_, _, held)| *held)
}

/// `(C* name of a `native class`, the Rust pointer that it is made of)`, for the ones that hold what they point at behind a pointer. So
/// they can hold an object behind `any` (section 5): `Shared<any Shape>`.
const POINTERS: &[(&str, &str)] = &[("Shared", "std::rc::Rc<std::cell::RefCell<{}>>"), ("Weak", "std::rc::Weak<std::cell::RefCell<{}>>")];

pub fn pointer(name: &str) -> Option<&'static str> {
    let name = crate::own::std_plain(name);
    POINTERS.iter().find(|(known, _)| *known == name).map(|(_, rust)| *rust)
}

pub fn has_class(name: &str) -> bool {
    class_path(name).is_some()
}

pub fn class_path(name: &str) -> Option<&'static str> {
    let name = crate::own::std_plain(name);
    CLASSES.iter().find(|(known, _)| *known == name).map(|(_, path)| *path)
}
