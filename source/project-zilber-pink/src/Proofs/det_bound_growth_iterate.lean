import Proofs.denominator_integrality_equiv
import Proofs.conjecture_ratios_lattice
import Proofs.subvariety_transcendence_framework
import Proofs.diophantine_approx_bound_4
import Proofs.bounded_approximation_2
import Proofs.bounded_approx_symplectic

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.iterate_growth_properties
open almost_complex_lattice_automorphic Matrix
open almost_complex_lattice_automorphic.W (integrality_conditions_main theta_functoriality irreducibility_and_nonzero)
open K (sc_reaches_class count_in_set)
open irreducible_triple_structure.iterate_growth_properties (val_eval_in_subring schwarz_lemma_bound_monotonicity integrality_preserved_under_ring_extension)
variable {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ}
theorem unit_matrix (p : 0 < R) (k : |(transpose_relation D.L ℤ).det| ≤ R) : theta_functoriality D D 1 R R :=
  ⟨⟨1, one_pos, p, fun i j => by rw [one_apply]; split_ifs <;> rfl⟩, rank_one.trans (Fintype.card_fin _),
    fun x => by rw [one_mul, mul_one, one_mulVec], fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) L.coe_matrix_one).trans (one_mulVec y)) m, k,
    fun x _ => Submodule.subset_span ⟨1, x, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, one_mulVec]⟩⟩

variable [Sc] {F : ℕ → ℕ}
variable (F) in
def Top : Prop := ∀ h ≤ 104, ∀ R, growth_param_conditions R → integral_matrix (tower_10_pow_100 h) R ≤ F R
variable (K : Top F)
include K
theorem bounded_existence_on_784_iterate (h : matrix_determinant_diophantine_approximation.linear_independence_bound_exponent_48) : approximation_valuation_bounds.bounded_existence_property_approximation_valuation_bounds_2 F := fun D R s a =>
  ((h D a D.n).bound_witness ⟨property_iff.2 s, s.2.1.1⟩).imp fun _ u => ⟨le_trans u.1 (K 48 (by omega) R s.1), u.2⟩
theorem indexed_setoid_lookup (h : matrix_determinant_diophantine_approximation.conjecture_vanishing_exponent_56_top_matrix_determinant_diophantine_approximation) : approximation_valuation_bounds.bounded_existence_property_n F := fun n R b l =>
  ((h n).bound_witness ⟨l, trivial⟩).imp fun _ u => ⟨le_trans u.1 (K 56 (by omega) R b), u.2⟩
variable (g : fast_growing_structure F) (emb : matrix_determinant_diophantine_approximation.conjecture_exponent_56_span_bound) (bounded_vanishing_extends : matrix_determinant_diophantine_approximation.conjecture_vanishing_exponent_56) (zmod_to_lattice_vector : conjecture_hypothesis_coercions.main_hypothesis_104_conjecture_hypothesis_coercions)
include g emb bounded_vanishing_extends zmod_to_lattice_vector
theorem map_int_to_rat (c : basis_existence_decomposition.exists_good_decomposition_basis_existence_decomposition R D) (k : |(transpose_relation D.L ℤ).det| ≤ R) : irreducible_triple_structure.denominable_element (iterate_99 F) D R := by
  obtain ⟨y, t, c⟩ := c
  obtain ⟨cr, int_to_real_matrix_map⟩ := pred_D_y_t_conjunction c
  have matrix_entry_bound_conjTranspose : matrix_determinant_diophantine_approximation.involutive_structure D y t := let ⟨_, _, _, _, _, _, d⟩ := cr; d.cut
  have sd := property_iff.1 int_to_real_matrix_map.1.1.1
  have n : D.n ≤ R := sd.2.1.1
  have zeta_norm_bounds : R ≤ F R := (fast_growing_bounds_algebraic.K.P.bound_A_monotone 9 R).trans (g.le R)
  have quarter_min := unit_matrix (lt_of_lt_of_le (by decide) sd.1) k
  have ex : W.root_system_parameters D 1 t t := fun i => ⟨(mul_one _).trans (one_mul _).symm, (matrix_entry_bound_conjTranspose.inv i).2.2.1⟩
  obtain ⟨c₁, l₁, h₁⟩ := (bounded_vanishing_extends D y t matrix_entry_bound_conjTranspose D.n).bound_witness ⟨int_to_real_matrix_map.1, n, trivial⟩
  obtain ⟨c₃, l₃, h₃⟩ := (zmod_to_lattice_vector D y t cr D.n).bound_witness ⟨int_to_real_matrix_map, n, trivial⟩
  obtain ⟨w₀, l₀, w_is_grade_zero, h₃⟩ := h₃.bound_witness ⟨int_to_real_matrix_map, n, trivial⟩
  replace l₀ : w₀ ≤ F R := le_trans l₀ (K 104 (by omega) R sd.1)
  obtain ⟨c₂, l₂, h₂⟩ := (emb w₀ w_is_grade_zero D y t matrix_entry_bound_conjTranspose D.n).bound_witness (R := F R) ⟨(polynomial_closure D y t).mono int_to_real_matrix_map.1 zeta_norm_bounds, n.trans zeta_norm_bounds, l₀⟩
  replace l₁ : c₁ ≤ F R := le_trans l₁ (K 56 (by omega) R sd.1)
  replace l₃ : c₃ ≤ F R := le_trans l₃ (K 104 (by omega) R sd.1)
  replace l₂ : c₂ ≤ F (F R) := le_trans l₂ (K 56 (by omega) _ (le_trans sd.1 zeta_norm_bounds))
  obtain ⟨⟨_, _, h₁⟩, _, _, h₂⟩ := And.intro h₁.exists_witness_bounded_search_witness h₂.exists_witness_bounded_search_witness
  replace h₁ := h₁ D 1 R t matrix_entry_bound_conjTranspose.exists_decomposition.1 le_rfl quarter_min ex
  replace h₂ := h₂ D 1 R t matrix_entry_bound_conjTranspose.exists_decomposition.1 le_rfl quarter_min ex
  replace h₃ := h₃ D 1 R t matrix_entry_bound_conjTranspose.exists_decomposition.1 le_rfl quarter_min ex
  have N : ∀ B, R ≤ B → ∀ a ≤ B, (R + B + a + 2) ^ c₁ ≤ iterate_99 F B ∧ (R + a + 2) ^ c₂ ≤ iterate_99 F B ∧ ∀ w ≤ (R + a + 2) ^ c₂,
      (R + a + w + 2) ^ c₃ ≤ iterate_99 F B ∧ A 1 ((R + a + w + B + 2) ^ c₃) ≤ iterate_99 F B := fun B b a l => by
    obtain ⟨s, e, -, property_B_monotone_in_R⟩ := val_eval_in_subring g (le_trans sd.1 b)
    have : sc_reaches_class s B 0 := ⟨(e 0).ge⟩
    have : sc_reaches_class s R 0 := ⟨b.trans (e 0).ge⟩
    have : sc_reaches_class s a 0 := ⟨l.trans (e 0).ge⟩
    have : sc_reaches_class s c₁ 1 := ⟨l₁.trans ((g.mono b).trans (e 1).ge)⟩
    have : sc_reaches_class s c₃ 1 := ⟨l₃.trans ((g.mono b).trans (e 1).ge)⟩
    have : sc_reaches_class s c₂ 2 := ⟨l₂.trans ((g.mono (g.mono b)).trans (e 2).ge)⟩
    rw [show iterate_99 F B = s.tower_10_pow_100 99 from (e 99).symm]
    refine ⟨count_in_set s _ _, count_in_set s _ _, fun w u => ?_⟩
    have : sc_reaches_class s w 3 := ⟨u.trans (count_in_set s _ _)⟩
    exact ⟨count_in_set s _ _, (ack_mono_right 6 (count_in_set s _ 9)).trans ((property_B_monotone_in_R 1 9 1 (by omega)).trans s.up)⟩
  refine ⟨t 0, fun B b => ⟨fun Γ j l f u v => h₁ Γ B j _ f u (N B b j l).1 v, fun M L => ?_⟩⟩
  obtain ⟨w, d, em⟩ := h₂ M L.1 L.2.1
  refine ⟨w, fun r z u v => schwarz_lemma_bound_monotonicity (em r z u v) (N B b M L.2.2).2.1, fun B' b' => ?_⟩
  obtain ⟨r, z, w', v, li, sp, u, nz, p⟩ := h₃ M w B' L.1 L.2.1 d
  have E := em r z li sp
  have lw := le_of_add_le_left E.pos.2.2.2.2
  refine ⟨r, z, w', v, li, sp, u.trans ((N B b M L.2.2).2.2 w lw).1, nz, fun l x a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => ?_⟩
  obtain ⟨z0, s, s0, q⟩ := p l x a1 a2 a3 a_le_t_minus_invR_times_J_with_Q (smoothness_elimination_density.K.zeta_one_nonzero E a3.1.1)
  exact integrality_preserved_under_ring_extension ⟨z0, s, s0, fun i => conjecture_hypothesis_coercions.P.property_z_monotone_in_R (q i) (le_of_eq (by push_cast; rfl))⟩ ((N B' (le_trans b b') M (L.2.2.trans b')).2.2 w lw).2
theorem pointwise_le_implies_growth_bound {E : ℕ → ℕ} (e : ∀ R, E R ≤ F R) (transfer_of_property_G : basis_existence_decomposition.coefficient_data_from_nonempty E) : irreducible_triple_structure.main_disjunction_or_reduction (iterate_99 F) := fun D R s h => by
  have l : E R ≤ iterate_99 F R :=
    (e R).trans (Function.monotone_iterate_of_id_le (fun x => (fast_growing_bounds_algebraic.K.P.bound_A_monotone 9 x).trans (g.le x)) (show 1 ≤ 99 by omega) R)
  by_cases c : ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure D.L D.y₀ g m)
  · obtain ⟨a, a1, m, m1, c, c1, c2, abs_le_one_cases⟩ := transfer_of_property_G.2 D R s h c
    exact .inl ⟨a, a1.trans l, m, m1.trans l, c, fun i j k => denominator_monotone (c1 i j k) l, fun i j k => denominator_monotone (c2 i j k) l,
      fun i => denominator_monotone (abs_le_one_cases i) l⟩
  obtain ⟨D', ι, X, x, ⟨-, -, _, ⟨sd, -⟩, -⟩, cr, b, q⟩ := transfer_of_property_G.1 D R s h c
  have k := b.2.2.2.2.1.trans (Nat.cast_le.2 x)
  obtain ⟨t, z⟩ := map_int_to_rat K g emb bounded_vanishing_extends zmod_to_lattice_vector cr k
  obtain ⟨_, _, _, _, _, _, _, _, ⟨d, -⟩, -⟩ := cr
  exact .inr ⟨D', ι, property_iff.1 ((theta_function_properties_trace_identities_and_valuation_bounds D').mono (property_iff.2 sd) l), d.cut.exists_decomposition.1, fun i j => denominator_monotone (q i j) l,
    ⟨descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.denominator_bound_monotone b.1 (le_trans (le_trans (by decide) sd.1) l), b.2.1, b.2.2.1, b.2.2.2.1, k.trans (Nat.cast_le.2 l), b.2.2.2.2.2⟩,
    t, fun B u => z B (le_trans l u)⟩

omit K g emb bounded_vanishing_extends zmod_to_lattice_vector [Sc]
theorem g_implies_g_iterated (g : fast_growing_structure F) (i : ℕ) : fast_growing_structure (iterate_99^[i] F) ∧ ∀ R, F R ≤ iterate_99^[i] F R := by
  have l : ∀ R, F R ≤ F^[99 ^ i] R :=
    Function.monotone_iterate_of_id_le (fun x => (fast_growing_bounds_algebraic.K.P.bound_A_monotone 9 x).trans (g.le x)) (Nat.one_le_pow i 99 (by decide))
  rw [iterate_eq_power_99]
  exact ⟨⟨g.mono.iterate _, fun R => (g.le R).trans (l R)⟩, l⟩
theorem iterate_topological_property (g : fast_growing_structure F) {i : ℕ} (l : 728 ≤ i) : @Top (scaled_matrix g) (iterate_99^[i] F) := fun _ _ R _ => lower_bound_iterate g (by omega) R
theorem iterate_784_property_a (g : fast_growing_structure F) (h : @matrix_determinant_diophantine_approximation.linear_independence_bound_exponent_48 (scaled_matrix g)) : approximation_valuation_bounds.bounded_existence_property_approximation_valuation_bounds_2 (iterate_99^[784] F) := @bounded_existence_on_784_iterate (scaled_matrix g) _ (iterate_topological_property g (by omega)) h
theorem iterate_784_property_b (g : fast_growing_structure F) (h : @matrix_determinant_diophantine_approximation.conjecture_vanishing_exponent_56_top_matrix_determinant_diophantine_approximation (scaled_matrix g)) : approximation_valuation_bounds.bounded_existence_property_n (iterate_99^[784] F) := @indexed_setoid_lookup (scaled_matrix g) _ (iterate_topological_property g (by omega)) h
theorem iterate_784_growth_bound (g : fast_growing_structure F) (emb : @matrix_determinant_diophantine_approximation.conjecture_exponent_56_span_bound (scaled_matrix g)) (bounded_vanishing_extends : @matrix_determinant_diophantine_approximation.conjecture_vanishing_exponent_56 (scaled_matrix g)) (zmod_to_lattice_vector : @conjecture_hypothesis_coercions.main_hypothesis_104_conjecture_hypothesis_coercions (scaled_matrix g)) (transfer_of_property_G : basis_existence_decomposition.coefficient_data_from_nonempty F) :
    irreducible_triple_structure.main_disjunction_or_reduction (iterate_99^[784] F) := (congrArg irreducible_triple_structure.main_disjunction_or_reduction (Function.iterate_succ_apply' iterate_99 783 F)).mpr
  (@pointwise_le_implies_growth_bound (scaled_matrix g) _ (iterate_topological_property g (by omega)) (g_implies_g_iterated g 783).1 emb bounded_vanishing_extends zmod_to_lattice_vector _ (g_implies_g_iterated g 783).2 transfer_of_property_G)

end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.iterate_growth_properties
