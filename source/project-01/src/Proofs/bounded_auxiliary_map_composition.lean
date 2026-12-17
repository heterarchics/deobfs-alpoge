module

public import Proofs.recursive_index_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil_list

lemma bounded_function_combinatorics {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hb : ∀ i, depends_on_single_coord (b · i)) (ratio_le_sum_cross : depends_on_single_coord v) (ho : depends_on_single_coord o) :
    is_pi_partial_homeomorph (10 * n + 5) fun x => is_unit_of_is_unit_submodule (o x = is_unit_of_is_unit_submodule (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, depends_on_single_coord fun x : ι ⊕ Bool → F => x (.inr t) := fun t => depends_on_single_coord.G_base_variable _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : depends_on_single_coord ci) t => decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison n (fun i => (ha i).multi_poly_index_map Sum.inl)
    (fun i => (hb i).multi_poly_index_map Sum.inl) h (w t)
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and (cmp (depends_on_single_coord.const 0) false) (cmp (ratio_le_sum_cross.multi_poly_index_map Sum.inl) true))
    (measurable_ternary_op (ho.multi_poly_index_map Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (a x) < fin_function_fin_equiv_combinatorics (b x) ∨ fin_function_fin_equiv_combinatorics (a x) = fin_function_fin_equiv_combinatorics (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, eq_one_iff_prop,
    ← encode_injective_combinatorics.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize fin_function_fin_equiv_combinatorics (a x) = A, fin_function_fin_equiv_combinatorics (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)
abbrev permutation_coding_structure := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.integral_valuation_lift ⊕ 𝓛.height_pi_product × Fin 𝓛.b ⊕ Fin 𝓛.poly_roots_set
abbrev is_annihilated_by_ad := ((𝓛.permutation_coding_structure ⊕ Option 𝓛.index_type_recursive_index_decomposition_3) ⊕ 𝓛.weierstrass_curve_lattice_embedding) ⊕ Fin 𝓛.T

def recursive_solution_conditions (y : 𝓛.permutation_coding_structure → F) (ok : F) (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (ar : 𝓛.weierstrass_curve_lattice_embedding → F) (ad : bool_vec 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.recursive_step_recursive_index_decomposition c rw (𝓛.combine_extensions_to c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def auxiliary_map_def (rw : 𝓛.index_type_recursive_index_decomposition_3 → F) (ar : 𝓛.weierstrass_curve_lattice_embedding → F) (ad : bool_vec 𝓛.T) :
    𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) × 𝓛.grid_or_option_type → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.extend_rw_to rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.permutation_coding_structure → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.index_type_recursive_index_decomposition_3 → F}
  {ar : (ι → F) → 𝓛.weierstrass_curve_lattice_embedding → F} {ad : (ι → F) → bool_vec 𝓛.T}

lemma bounded_auxiliary_map (hrw : ∀ k, depends_on_single_coord (rw · k)) (matrix_det_norm_lower_bound : ∀ k, depends_on_single_coord (ad · k)) (u k) :
    depends_on_single_coord fun x => 𝓛.extend_rw_to (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, matrix_det_norm_lower_bound _, depends_on_single_coord.const (𝓛.cn u t)]
lemma measurable_composition_with_indexed_maps (hrw : ∀ k, depends_on_single_coord (rw · k)) (adjoint_kernel_orthogonality : ∀ k, depends_on_single_coord (ar · k)) (matrix_det_norm_lower_bound : ∀ k, depends_on_single_coord (ad · k)) (c i k) :
    depends_on_single_coord fun x => 𝓛.combine_extensions_to c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, depends_on_single_coord.const _, hrw _]
  exacts [adjoint_kernel_orthogonality _, adjoint_kernel_orthogonality _, bounded_auxiliary_map hrw matrix_det_norm_lower_bound _ _]
lemma measurable_triple_composition (hrw : ∀ k, depends_on_single_coord (rw · k)) (adjoint_kernel_orthogonality : ∀ k, depends_on_single_coord (ar · k)) (matrix_det_norm_lower_bound : ∀ k, depends_on_single_coord (ad · k)) (k) :
    depends_on_single_coord fun x => 𝓛.auxiliary_map_def (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, bounded_auxiliary_map hrw matrix_det_norm_lower_bound _ _, adjoint_kernel_orthogonality _]

lemma measurable_equality_predicate_with_bound (c) {d : (ι → F) → 𝓛.bounded_valuation_growth → 𝓛.grid_or_option_type → F} {z : (ι → F) → 𝓛.integral_valuation_lift → F} (hrw : ∀ k, depends_on_single_coord (rw · k))
    (hd : ∀ i k, depends_on_single_coord (d · i k)) (hz : ∀ k, depends_on_single_coord (z · k)) (k) :
    is_pi_partial_homeomorph (10 * 𝓛.b + 5) fun x => is_unit_of_is_unit_submodule (z x k = 𝓛.recursive_step_recursive_index_decomposition c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = is_unit_of_is_unit_submodule i.isLeft * b) (by omega)
  · exact bounded_function_combinatorics (fun t => hd i (.inl (some t))) (fun t => depends_on_single_coord.const (inv_fun_decode 𝓛.b c t)) (hd _ _) (hz _)
  · exact degree_monotone_circuit_complexity_encoding (measurable_ternary_op (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma measurable_combined_predicate_with_complex_bound (hy : ∀ k, depends_on_single_coord (y · k)) (h_theta_param : depends_on_single_coord ok) (hrw : ∀ k, depends_on_single_coord (rw · k)) (adjoint_kernel_orthogonality : ∀ k, depends_on_single_coord (ar · k))
    (matrix_det_norm_lower_bound : ∀ k, depends_on_single_coord (ad · k)) :
    is_pi_partial_homeomorph (1 + ((𝓛.H + 1) * (card 𝓛.integral_valuation_lift * (10 * 𝓛.b + 5)) + (card 𝓛.height_pi_product * 𝓛.b + 𝓛.poly_roots_set)))
      fun x => is_unit_of_is_unit_submodule (𝓛.recursive_solution_conditions (y x) (ok x) (rw x) (ar x) (ad x)) :=
  degree_monotone_circuit_complexity_encoding (measurable_and (measurable_ternary_op h_theta_param h_theta_param h_theta_param fun a _ _ => a = 1) (measurable_and
    (measurable_forall fun c => measurable_forall fun k =>
      measurable_equality_predicate_with_bound c hrw (measurable_composition_with_indexed_maps hrw adjoint_kernel_orthogonality matrix_det_norm_lower_bound c) (fun k => hy (.inr (.inl (c, k)))) k) (measurable_and
    (measurable_forall fun q => measurable_forall fun t => measurable_ternary_op (hy _) (hrw _) h_theta_param fun a b _ => a = b)
    (measurable_forall fun r => measurable_ternary_op (hy _) (hrw _) h_theta_param fun a b _ => a = b)))) (by simp)
end
end complex_structure_circuit_complexity_encoding

namespace elimination_data_witt_vector_valuation_filtration_3
variable {𝓛 : complex_structure_circuit_complexity_encoding} {p : elimination_data_witt_vector_valuation_filtration_3 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.density_condition_good_points_density)
include hb ok

lemma characterization_of_evaluation_encoding (hψ : 𝓛.good_key_property) (g : bool_vec 𝓛.T) (y : 𝓛.permutation_coding_structure → F) :
    𝓛.recursive_solution_conditions y 1 (p.combined_evaluation_function g) (p.tensor_product_sum g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.color_weight_function c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.F_b_relation (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = is_unit_of_is_unit_submodule (p.source_lookup (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.combined_evaluation_function g (.inr (u, none)) = is_unit_of_is_unit_submodule (p.source_lookup (g, u) ≠ none) := fun u => by
    simp only [combined_evaluation_function, Sum.elim_inr]
    rcases p.source_lookup (g, u) with _ | c <;> simp
  simp only [complex_structure_circuit_complexity_encoding.recursive_solution_conditions, true_and, encode_inr_inl_eq_pair ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.fixed_point_equivalence (encoding_surjectivity_witness hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma unique_extension_of_function_with_bounded_fibers {Θ : (bool_vec 𝓛.T → 𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) × 𝓛.grid_or_option_type → F) → weight_data}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : bool_vec 𝓛.T × 𝓛.height_pi_product, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = is_unit_of_is_unit_submodule (∀ g p v, x g (.inr (.inr p, v)) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : bool_vec 𝓛.T → 𝓛.weierstrass_curve_lattice_embedding → F) : Θ (fun g => 𝓛.auxiliary_map_def (p.combined_evaluation_function g) (ar g) g) = is_unit_of_is_unit_submodule (ar = p.tensor_product_sum) := by
  have key : ∀ (o : bool_vec 𝓛.T × 𝓛.height_pi_product) t, 𝓛.auxiliary_map_def (p.combined_evaluation_function o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.F_b_relation o t :=
    fun o t => encode_inr_inl_eq_pair ok ..
  rw [hΘ _ (by simpa only [key] using fiber_card_bound_evaluation_encoding hb ok) (by simpa only [key] using decode_bounded_by_H hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end elimination_data_witt_vector_valuation_filtration_3

lemma complex_structure_circuit_complexity_encoding.card_le_H_plus_one_times_card (𝓛 : complex_structure_circuit_complexity_encoding) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T) : card 𝓛.index_type_recursive_index_decomposition_3 ≤ (𝓛.H + 1) * card 𝓛.integral_valuation_lift := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.W_x_T_l = w, card 𝓛.primrec_family_exists = l, card 𝓛.quasi_norm_structure = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.poly_roots_set * 2 + 𝓛.hermitian_bilinear_form_pure)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.quadratic_fourier_condition + (𝓛.poly_roots_set * 2 + 𝓛.hermitian_bilinear_form_pure))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.quadratic_fourier_condition + (𝓛.poly_roots_set * 2 + 𝓛.hermitian_bilinear_form_pure)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma complex_structure_circuit_complexity_encoding.card_plus_le_card (𝓛 : complex_structure_circuit_complexity_encoding) : 𝓛.quadratic_fourier_condition + 𝓛.poly_roots_set ≤ card 𝓛.integral_valuation_lift := by
  have : card 𝓛.bounded_valuation_growth * 1 ≤ card 𝓛.bounded_valuation_growth * card (Bool ⊕ 𝓛.coproduct_type) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.quadratic_fourier_condition + 𝓛.poly_roots_set ≤ card 𝓛.bounded_valuation_growth := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.bounded_valuation_growth]; omega

lemma complex_structure_circuit_complexity_encoding.cardinality_lower_bounds_for_large_T {𝓛 : complex_structure_circuit_complexity_encoding} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.index_type_recursive_index_decomposition_3) < x ∧ card 𝓛.weierstrass_curve_lattice_embedding ≤ x ∧
      c * card 𝓛.height_pi_product * (card 𝓛.grid_or_option_type + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.integral_valuation_lift * (10 * 𝓛.b + 5)) + (card 𝓛.height_pi_product * 𝓛.b + 𝓛.poly_roots_set)) ≤ x := by
  have raw := 𝓛.card_le_H_plus_one_times_card reduction_coordinate_height_dichotomy
  have eval_right_branch : 𝓛.quadratic_fourier_condition + 𝓛.poly_roots_set ≤ (𝓛.H + 1) * card 𝓛.integral_valuation_lift := 𝓛.card_plus_le_card.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.grid_or_option_type ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.weierstrass_curve_lattice_embedding = (card 𝓛.height_pi_product + 𝓛.quadratic_fourier_condition) * card 𝓛.grid_or_option_type := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have primrec2_pair_fst : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have primrec2_const_second : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.integral_valuation_lift + c * card 𝓛.height_pi_product + card 𝓛.height_pi_product + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans primrec2_const_second)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.integral_valuation_lift + card 𝓛.height_pi_product + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.integral_valuation_lift = n, card 𝓛.height_pi_product = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem main_existence_theorem_circuit_complexity_encoding_5 {𝓛 : complex_structure_circuit_complexity_encoding} {x c : ℕ} (hψ : 𝓛.good_key_property) (hn : 𝓛.bounded_collision_scheme c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (reduction_coordinate_height_dichotomy : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.integral_valuation_lift + 1) + (c + 1) * (card 𝓛.height_pi_product + 1)) * 𝓛.T ^ 5 ≤ x)
    (z_sub_x_ne_zero : x ≤ 2 ^ 𝓛.T) : uniformly_expressible_family (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : good_pairing_structure 𝓛 x) (y : bool_vec 𝓛.T → 𝓛.permutation_coding_structure → F) =>
      is_unit_of_is_unit_submodule (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.build_chain_data fun g k => y g (.inl k)).color_weight_function c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.build_chain_data fun g k => y g (.inl k)).F_b_relation (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          is_unit_of_is_unit_submodule ((P.build_chain_data fun g k => y g (.inl k)).source_lookup (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := complex_structure_circuit_complexity_encoding.cardinality_lower_bounds_for_large_T h5 reduction_coordinate_height_dichotomy h7
  obtain ⟨Θ, hΘ, h_grid_option⟩ := hn 𝓛.grid_or_option_type
  have hrw : ∀ k, depends_on_single_coord fun z : 𝓛.is_annihilated_by_ad → F => z (.inl (.inl (.inr (some k)))) := fun _ => depends_on_single_coord.G_base_variable _
  have adjoint_kernel_orthogonality : ∀ k, depends_on_single_coord fun z : 𝓛.is_annihilated_by_ad → F => z (.inl (.inr k)) := fun _ => depends_on_single_coord.G_base_variable _
  have matrix_det_norm_lower_bound : ∀ k, depends_on_single_coord fun z : 𝓛.is_annihilated_by_ad → F => z (.inr k) := fun _ => depends_on_single_coord.G_base_variable _
  have loc := uniformly_expressible_family.implies_loc (T := 𝓛.T) (I := good_pairing_structure 𝓛 x) (degree_monotone_circuit_complexity_encoding (complex_structure_circuit_complexity_encoding.measurable_combined_predicate_with_complex_bound (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => depends_on_single_coord.G_base_variable _) (depends_on_single_coord.G_base_variable (.inl (.inl (.inr none)))) hrw adjoint_kernel_orthogonality matrix_det_norm_lower_bound) main_theorem_chain_3_main_implication_chains)
  have psi := (uniformly_expressible_family.of_le_pow_two (I := good_pairing_structure 𝓛 x) (frobenius_power_apply.mono hΘ main_theorem_chain_2_main_implication_chains)).comp _ (complex_structure_circuit_complexity_encoding.measurable_triple_composition hrw adjoint_kernel_orthogonality matrix_det_norm_lower_bound)
  refine (uniformly_expressible_family.fin_succ_is_type_fn h5 ((psi.mul loc).sum_inl_extension fun _ g => g).G_sum Sum.inl _ (fun P => P.fn) s1 z_sub_x_ne_zero).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_ite_eq_ite_all, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, prop_to_field_indicator_true, one_mul, elimination_data_witt_vector_valuation_filtration_3.unique_extension_of_function_with_bounded_fibers hb (P.ok _ hg) h_grid_option, sum_ite_eq_right, elimination_data_witt_vector_valuation_filtration_3.characterization_of_evaluation_encoding hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, prop_to_field_indicator_false, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [indicator_of_false fun h => zero_ne_one (h 0).1, mul_zero]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
