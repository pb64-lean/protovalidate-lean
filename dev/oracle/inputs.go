package main

import (
	"math"
	"strings"
	"time"
)

// Go carriers for the independently frozen CEL expressions. In particular,
// preserve the original widths and signed zero in the protobuf inputs.
func inputs() map[string]any {
	innerRows := func(qty uint32) map[string]any {
		return map[string]any{"tag": "t", "rows": []map[string]map[string]uint32{{"inner": {"qty": qty}}}}
	}

	longWhole := "1" + strings.Repeat("0", 1000)
	m := map[string]any{}
	put := func(v any, names ...string) {
		for _, name := range names {
			if _, ok := m[name]; ok {
				panic("duplicate input " + name)
			}
			m[name] = v
		}
	}
	put(int64(0),
		"subtraction_not_natural", "subtraction_negative", "literal_negative_division",
		"literal_negative_remainder", "literal_negative_product", "double_negation",
		"concat_signed_subtraction", "false_binder", "list_literal_subtraction",
		"map_literal_subtraction", "conditional_signed", "conditional_negative",
		"map_value_error", "map_key_error", "list_int64_index",
		"bool_order_error", "bool_order_null_error", "bool_le_error",
		"bool_gt_error", "bool_ge_error", "bool_eq_error",
		"bool_ne_error", "bool_eq_null_error", "bool_ne_null_error",
		"dynamic_non_null")
	put(uint64(0),
		"conditional_unsigned", "conditional_unsigned_no_wrap", "list_boolean_error",
		"list_boolean_absorbed", "null_double_ne_skip", "null_division_ne_skip",
		"null_int_ne_skip", "null_double_eq_skip", "null_division_eq_skip",
		"null_int_eq_skip")
	put(int64(math.MinInt32), "conditional_signed_no_wrap")
	put(float32(1.1), "conditional_float", "membership_float_precision")
	put(uint64(1),
		"list_boolean_false", "uint_division_zero", "null_double_valid",
		"null_predicate_error", "null_absorbed_error", "null_double_ne_error",
		"null_division_ne_error", "null_int_ne_error", "null_double_eq_error",
		"null_division_eq_error", "null_int_eq_error", "null_double_negated_eq_error",
		"null_division_negated_eq_error", "null_int_negated_eq_error")
	put([]int64{0}, "map_boolean_error", "count_predicate_absorbed")
	put([]int64{1},
		"map_boolean_false", "all_false_predicate_absorbs", "computed_negative_index",
		"computed_last_index", "dynamic_double_index", "dynamic_fractional_index",
		"dynamic_oversized_index")
	put([]int64{0, 1},
		"map_filtered_boolean_error", "map_filtered_boolean_skip", "exists_error_absorbed",
		"filter_predicate_absorbed", "filtered_map_skips_error", "filtered_map_selected_error",
	)
	put(int64(1),
		"division_zero", "modulo_zero", "constant_error_absorbed",
		"not_and_absorbed", "not_and_absorbed_left", "not_or_absorbed",
		"or_equality_absorbed", "and_equality_absorbed", "or_equality_error",
		"bool_order_false_nonnull", "condition_absorbed", "condition_error",
		"nested_condition_absorbed", "conditional_skip_false_term", "conditional_skip_true_term",
		"bool_conversion_predicate", "string_bool_predicate")
	put(int64(-9223372036854775808), "division_overflow", "modulo_overflow")
	put(int64(-7), "division_negative", "modulo_negative")
	put(int32(-2147483648), "division_i32_widening")
	put("invalid",
		"int_conversion_invalid", "bool_conversion_invalid", "timestamp_invalid",
		"timestamp_error_absorbed", "duration_invalid", "duration_error_absorbed",
	)
	put("42", "int_conversion_valid", "uint_conversion_valid")
	put("+42", "int_conversion_plus", "uint_conversion_plus")
	put("-9223372036854775808", "int_conversion_min")
	put("9223372036854775808", "int_conversion_overflow")
	put(uint64(18446744073709551615), "int_conversion_uint_overflow")
	put(math.NaN(),
		"float_nan_reflexivity", "float_nan_inequality", "int_conversion_nan",
	)
	put(float64(math.Copysign(0, -1)), "float_signed_zero")
	put(float32(math.NaN()), "float32_nan")
	put([]float64{math.NaN(), math.NaN()}, "unique_nan")
	put([]float64{math.Copysign(0, -1), 0.0}, "unique_float_signed_zero")
	put([]float64{1.5, 1.5}, "unique_float_repeated")
	put([]float64{1.5, 2.0}, "unique_float_distinct")
	put(int32(-1),
		"membership_subtraction", "membership_computed_key", "list_int32_negative_index",
	)
	put(int32(0), "membership_subtraction_not_zero", "list_int32_index")
	put([]uint32{0},
		"array_unsigned_no_wrap", "array_concat_no_wrap", "array_conditional_no_wrap",
		"nested_array_siblings", "nested_literal_select", "nested_array_choice",
		"nested_list_choice", "nested_uint32", "nested_exists",
	)
	put([]int32{math.MinInt32},
		"array_signed_no_wrap", "nested_int32_high", "nested_map_literal",
	)
	put([]int32{math.MaxInt32},
		"array_negative_no_wrap", "nested_int32_low", "nested_map_filter",
	)
	put([]int32{math.MinInt32, math.MaxInt32}, "array_signed_boundaries")
	put([]int32{-1}, "array_computed", "nested_membership")
	put([]uint32{1},
		"array_mixed", "nested_mixed_equality", "nested_map_equality",
	)
	put([]uint32{math.MaxUint32},
		"array_mixed_sign", "nested_mixed_inequality", "nested_index_valid",
	)
	put([]int32{-1, math.MaxInt32}, "array_filter_exists")
	put([]float64{math.NaN()},
		"nested_float_nan", "array_float_nan", "membership_nan_array",
		"nan_all_error")
	put([][]int32{{0}, {1}}, "nested_membership_int32")
	put([][]uint32{{1}}, "nested_membership_uint32")
	put([][]string{{"x"}}, "nested_membership_string")
	put([]int32{1}, "nested_mixed_membership")
	put(map[string][]uint32{"k": {1}}, "nested_map_membership")
	put(map[uint32]string{0: "foo"},
		"map_mixed_keys", "nested_key_choice", "map_uint32_key",
		"map_uint32_key_overflow", "map_uint32_dynamic_overflow", "map_uint32_missing_negated",
		"map_uint32_dyn_zero", "map_uint32_dyn_high", "map_uint32_dyn_negated",
		"map_uint32_double_high")
	put(map[uint32]string{math.MaxUint32: "foo"}, "map_mixed_keys_no_wrap", "map_uint32_dyn_negative")
	put([]string{"y"}, "array_string_choice")
	put([][]int32{{1}}, "nested_list_array")
	put(map[string]uint32{"k": 0}, "nested_map_choice")
	put(map[uint32]string{1: "foo"}, "computed_key_choice")
	put(map[string][]uint32{"k": {0}}, "nested_map_array_choice")
	put(map[string]any{"tag": "t", "rows": []map[string]uint32{{"count": 0}}}, "rows_uint32", "rows_present")
	put(map[string]any{"tag": "t", "rows": []map[string]int32{{"count": math.MinInt32}}}, "rows_int32")
	put(map[string]any{"tag": "t", "rows": []map[string]int32{{"count": 0}}}, "rows_int32_zero")
	put(innerRows(0), "rows_inner_no_wrap", "rows_inner_default")
	put(innerRows(7), "rows_inner_present")
	put(map[string]uint32{"inner": 0},
		"nested_map", "nested_map_select", "nested_map_has",
	)
	put(map[string]uint32{}, "nested_map_absent")
	put([]map[uint32][]int32{{0: {math.MaxInt32}}}, "nested_carrier")
	put(map[int32]string{math.MaxInt32: "foo"}, "map_int32_key_underflow")
	put(map[int32]string{math.MinInt32: "foo"},
		"map_int32_key_min", "map_int32_dyn_high", "map_int32_dyn_negated",
	)
	put(map[int32]string{0: "foo"}, "map_int32_dyn_zero")
	put(map[uint64]string{math.MaxInt64: "foo"}, "map_uint64_dyn_max")
	put(map[uint64]string{math.MaxUint64: "foo"}, "map_uint64_dyn_negative")
	put(map[int64]string{0: "foo"}, "map_int64_double_zero", "map_int64_double_fraction")
	put(map[int64]string{-1: "foo"}, "map_int64_double_negative")
	put(map[int64]string{9007199254740993: "foo"}, "map_int64_double_no_round")
	put(map[int64]string{math.MinInt64: "foo"}, "map_int64_double_min", "map_int64_dyn_high")
	put(map[uint64]string{1 << 63: "foo"}, "map_uint64_double_large")
	put(map[int32]string{-2: "foo"}, "map_int32_double_negative")
	put(map[int64]string{math.MaxInt64: "foo"}, "map_int64_dyn_max")
	put([]float32{float32(math.Copysign(0, -1))}, "array_float_signed_zero")
	put([]float32{1.1}, "array_float_precision")
	put("192.0.2.1", "ip_conditional", "ip_conversion")
	put("192.168.1.1/24",
		"ip_prefix_collection_bool", "ip_prefix_boolean_error", "ip_prefix_strict_error",
	)
	put("example.com", "host_and_port_error")
	put("bad host", "host_and_port_error_negated")
	put("example.com:80", "host_and_port_error_absorbed")
	put("2001:db8::1", "ip_computed")
	put("192.0.2.0/24", "ip_prefix_conditional")
	put(math.Inf(1), "infinity_conditional")
	put(math.Inf(-1), "infinity_opposite_sign")
	put(math.NaN(),
		"membership_nan", "nan_negated_less", "nan_negated_self_order",
		"nan_order_absorbed", "mixed_nan_order_error", "mixed_nan_order_absorbed",
		"uint_conversion_nan", "string_float_nan")
	put([]float64{math.Copysign(0, -1)}, "membership_signed_zero")
	put([]int64{-1, 1}, "membership_mixed_unsigned")
	put([]int64{-1}, "membership_uint_not_wrapped")
	put([]int64{math.MinInt32}, "membership_int32_not_wrapped")
	put(uint64(2), "membership_uint32")
	put([]int64{1, 1}, "membership_enum_alias")
	put([]float64{math.NaN(), 2}, "nan_all_false_absorbs")
	put(float64(9007199254740992), "mixed_double_int_equality", "mixed_double_int_order")
	put(int64(9007199254740993), "mixed_int_double_equality", "mixed_int_double_order")
	put(float64(18446744073709551616.0), "mixed_double_uint_equality", "mixed_double_uint_order")
	put(int64(-1), "mixed_negative_signed_unsigned", "uint_conversion_negative")
	put(float32(3.5), "int_conversion_float32")
	put(int64(2), "bool_order_true")
	put(map[string]any{"tag": "t"}, "null_message_ne")
	put(map[string]any{"tag": ""}, "null_message_eq")
	put(map[string]any{"tag": "t", "rows": []any{}}, "null_missing_row")
	put(true, "null_conditional_error", "null_conditional_negated")
	put(false, "null_conditional_skip")
	put("bad", "null_timestamp_error", "null_duration_error")
	put([]int64{0, -1}, "all_error_absorbed", "exists_unabsorbed_error")
	put([]int64{1, 2}, "negated_all_dependent_index", "dynamic_uint_index")
	put([]int64{}, "all_empty_skips_index")
	put("T", "bool_conversion_capital_t")
	put("F", "bool_conversion_capital_f")
	put("",
		"bool_conversion_empty", "size_negative_difference", "size_difference_not_zero",
		"double_string_literal", "duration_dynamic_overflow_null", "standalone_uint_position",
	)
	put(-0.5, "uint_conversion_negative_fraction")
	put("18446744073709551616", "uint_conversion_string_overflow")
	put(float64(math.MinInt64), "int_conversion_min_double")
	put("x", "size_negative_negation")
	put([]string{"", "ok"}, "list_dynamic_uint_index", "list_dynamic_double_index")
	put([]byte{255},
		"bytes_order", "bytes_identity", "string_bytes_invalid_utf8",
		"string_bytes_error_absorbed")
	put(time.Unix(0, 0).UTC(),
		"timestamp_equal_unknown", "timestamp_sub_min_duration", "timestamp_sub_negatable_duration",
	)
	put(time.Second, "duration_equal_unknown")
	put("+1_5e-1", "double_string_decimal")
	put("0X_1.8P0", "double_string_hex")
	put(" 0", "double_string_invalid")
	put("-Infinity", "double_string_infinite")
	put("nAn", "double_string_nan")
	put("1e309", "double_string_overflow")
	put("1e-99999", "double_string_underflow")
	put(longWhole+"e-1000", "double_string_long_fallback")
	put(longWhole+"e-982", "double_string_long_fast")
	put(1.5, "string_float_fraction")
	put(1.0, "string_float_integral")
	put(1e-7, "string_float_small")
	put(math.Copysign(0, -1), "string_float_negative_zero")
	put([]byte("hello"), "string_bytes_utf8")
	put("1970-01-01t00:00:00z", "timestamp_lowercase")
	put("0000-01-01T00:00:00Z", "timestamp_year_zero")
	put("1970-01-01T0:00:00Z", "timestamp_single_hour")
	put("1970-01-01T00:00:00,1Z", "timestamp_comma_fraction")
	put("1970-01-02T00:00:00+24:00", "timestamp_large_offset")
	put("1970-01-01T01:00:00+00:60", "timestamp_offset_minute")
	put("0", "duration_zero")
	put("-0", "duration_negative_zero")
	put(".5s", "duration_fraction_no_integer")
	put("1.s", "duration_fraction_no_digits")
	put(".s", "duration_fraction_empty")
	put("1μs", "duration_greek_micro")
	put("9223372036854775807ns", "duration_max")
	put("9223372036854775807.4ns", "duration_max_truncated")
	put("9223372036854775807.99999999999999999ns", "duration_max_rounded_overflow")
	put("9223372036854775808ns", "duration_positive_overflow")
	put("-9223372036854775808ns", "duration_negative_min")
	put("-9223372036854775808.99999999999999999ns", "duration_min_rounded_overflow")
	put("0.00000000005000m", "duration_fraction_order")
	put("0.016000000000000000000024s", "duration_fraction_cutoff")
	put("9223372036854775808ns9223372036854775808ns", "duration_uint64_sum")
	put(time.Unix(253402300799, 0).UTC(), "timestamp_add_overflow", "timestamp_sub_duration_overflow")
	put(time.Unix(9223372037, 0).UTC(), "timestamp_diff_seconds_overflow")
	put(time.Unix(-9223372037, 145224192).UTC(), "timestamp_diff_seconds_underflow")
	put(time.Duration(math.MaxInt64), "duration_add_overflow")
	put(time.Duration(math.MinInt64), "duration_sub_overflow")
	put(map[string]any{"labels": map[uint64]string{1: "ok"}}, "sparse_uint_map")
	put(map[uint64]string{1: "ok"}, "standalone_uint_map")
	put(map[uint64]string{2: "ok"}, "standalone_uint_map_missing")
	return m
}
