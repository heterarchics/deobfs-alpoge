import Proofs.arithmetic_subgroup_transversal
import Proofs.bounded_pseudoinverse
import Proofs.bounded_complex_properties
import Proofs.ackermann_growth_bound_2
import Proofs.matrix_cover_decomp

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace automorphic_transfer_framework.ideal_saturation_main_theorems.N
open Matrix Complex almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.S AddSubgroup Kronecker
open matrix_quadratic_form_bounds (fin_g_coproduct anti_commutes_with_J matrix_over cast_to_complex omega_is_good multiplicative_submultiplicative)
open theta_series_lie_algebra (submodule_of_sub make_tuple fromBlocks_2 g_inverse_lipschitz is_product_function neighborhood_structure delta_i real_cast_bound_at_level fixes_low_vectors stabilizes_low_vectors)
open approximation_growth_bounds (growth_param_conditions E Le)
open fast_growing_bounds_algebraic (rational_bounded_by)
open fast_growing_bounds_algebraic.B (bounded_at_level matrix_entry_bound_diophantine_approximation_bounds_7)

class local_chart_structure_nonvanishing_interpolation (Ω : ℕ) (a : Type) [Fintype a] : Prop where
  le : Fintype.card a ≤ Ω
def spectral_gap_data {a b : Type} (ν Ω : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, rational_bounded_by (E ν Ω) (A x y)
def structure_factorization_bound (ν Ω : ℕ) (P : ℕ → Prop) : Prop := ∀ M, 0 < M → (E ν Ω).factorial ∣ M → P M
variable {Ω ν ν' : ℕ} [f_preserves_bound : Fact (growth_param_conditions Ω)]
section
variable {a b c d : Type} {P Q : ℕ → Prop}
theorem structure_factorization_bound.mono (h : structure_factorization_bound ν Ω P) (l : ν ≤ ν' := by omega) : structure_factorization_bound ν' Ω P := fun M o e =>
  h M o ((Nat.factorial_dvd_factorial (approximation_growth_bounds.E_mono_left l Ω)).trans e)
theorem structure_factorization_bound.ex (h : structure_factorization_bound ν Ω P) : ∃ M, 0 < M ∧ M ≤ E (ν + 1) Ω ∧ P M :=
  ⟨_, Nat.factorial_pos _, approximation_growth_bounds.approximate_function f_preserves_bound.1 (Le.le_factorial (.le_of_le_R le_rfl)), h _ (Nat.factorial_pos _) dvd_rfl⟩
theorem divisibility_property_and (h : structure_factorization_bound ν Ω P) (h' : structure_factorization_bound ν Ω Q) : structure_factorization_bound ν Ω fun M => P M ∧ Q M := fun M o e => ⟨h M o e, h' M o e⟩
theorem divisibility_property_implication (h : structure_factorization_bound ν Ω P) (i : ∀ M, 0 < M → P M → Q M) : structure_factorization_bound ν Ω Q := fun M o e => i M o (h M o e)
theorem divisibility_property_univ {P : a → ℕ → Prop} (h : ∀ i, structure_factorization_bound ν Ω (P i)) : structure_factorization_bound ν Ω fun M => ∀ i, P i M := fun M o e i => h i M o e
theorem prime_at_least_two : 2 ≤ E ν Ω := le_trans (by norm_num) (f_preserves_bound.1.E ν)
namespace spectral_gap_data
variable {A A' : Matrix a b ℚ} {q : ℚ}
theorem ad_mul_vec_swap_right (h : spectral_gap_data ν Ω A) : matrix_entry_bound_diophantine_approximation_bounds_7 0 (E ν Ω) A := fun x y => .le_of_le_R (h x y) le_rfl
theorem mono (h : spectral_gap_data ν Ω A) (l : ν ≤ ν' := by omega) : spectral_gap_data ν' Ω A := fun x y => fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds (h x y) (approximation_growth_bounds.E_mono_left l Ω)
theorem transpose_2 (h : spectral_gap_data ν Ω A) : spectral_gap_data ν Ω Aᵀ := fun x y => h y x
theorem neg_2 (h : spectral_gap_data ν Ω A) : spectral_gap_data ν Ω (-A) := fun x y => (h.ad_mul_vec_swap_right x y).neg_2.bound_witness (f_preserves_bound.1.E ν)
theorem integrable_zero_2 : spectral_gap_data ν Ω (0 : Matrix a b ℚ) := fun _ _ => ⟨by simp, one_le_two.trans prime_at_least_two⟩
theorem one_2 [DecidableEq a] : spectral_gap_data ν Ω (1 : Matrix a a ℚ) := fun x y => (matrix_entry_bound_diophantine_approximation_bounds_7.one_2 (j := 0) x y).bound_witness (f_preserves_bound.1.E ν)
theorem add (h : spectral_gap_data ν Ω A) (h' : spectral_gap_data ν Ω A') : spectral_gap_data (ν + 1) Ω (A + A') := fun x y => (h.ad_mul_vec_swap_right.add h'.ad_mul_vec_swap_right x y).approximate_function f_preserves_bound.1
theorem sub_2 (h : spectral_gap_data ν Ω A) (h' : spectral_gap_data ν Ω A') : spectral_gap_data (ν + 1) Ω (A - A') := fun x y => (h.ad_mul_vec_swap_right.sub_2 h'.ad_mul_vec_swap_right x y).approximate_function f_preserves_bound.1
theorem smul (h : rational_bounded_by (E ν Ω) q) (h' : spectral_gap_data ν Ω A) : spectral_gap_data (ν + 1) Ω (q • A) := fun x y => (matrix_entry_bound_diophantine_approximation_bounds_7.smul (.le_of_le_R h le_rfl) h'.ad_mul_vec_swap_right x y).approximate_function f_preserves_bound.1
theorem proj_second_component {C : Matrix c d ℚ} (h : spectral_gap_data ν Ω A) (h' : spectral_gap_data ν Ω C) : spectral_gap_data (ν + 1) Ω (A ⊗ₖ C) := fun x y =>
  ((h.ad_mul_vec_swap_right x.1 y.1).mul (h'.ad_mul_vec_swap_right x.2 y.2)).approximate_function f_preserves_bound.1
theorem fromBlocks_2 {B : Matrix a d ℚ} {C : Matrix c b ℚ} {Y : Matrix c d ℚ} (h : spectral_gap_data ν Ω A) (h' : spectral_gap_data ν Ω B) (k : spectral_gap_data ν Ω C) (k' : spectral_gap_data ν Ω Y) :
    spectral_gap_data ν Ω (fromBlocks A B C Y) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem row_at_label {C : Matrix c b ℚ} (h : spectral_gap_data ν Ω A) (k : spectral_gap_data ν Ω C) : spectral_gap_data ν Ω (fromRows A C) := by
  rintro (i | i)
  exacts [h i, k i]
theorem neg_ones_matrix {g : ℕ} : spectral_gap_data ν Ω (-J (Fin g) ℚ) := neg_2 (fromBlocks_2 integrable_zero_2 one_2.neg_2 one_2 integrable_zero_2)
variable [Fintype b] [local_chart_structure_nonvanishing_interpolation Ω b]
theorem vec_single_of_vanishing [DecidableEq b] (h : ∀ k i, rational_bounded_by (E ν Ω) ((A *ᵥ Pi.single k 1) i)) : spectral_gap_data ν Ω A := fun i k => by
  have := h k i
  rwa [mulVec_single_one] at this
theorem mul {C : Matrix b c ℚ} (h : spectral_gap_data ν Ω A) (h' : spectral_gap_data ν Ω C) : spectral_gap_data (ν + 1) Ω (A * C) := fun x y =>
  (matrix_entry_bound_diophantine_approximation_bounds_7.mul (f_preserves_bound.1.E ν) (approximation_growth_bounds.le_R_implies_le_E ν local_chart_structure_nonvanishing_interpolation.le) h.ad_mul_vec_swap_right h'.ad_mul_vec_swap_right x y).approximate_function f_preserves_bound.1
theorem height_sum_le_bounded_arithmetic_instances_3 {f : b → Matrix a c ℚ} (h : ∀ i, spectral_gap_data ν Ω (f i)) : spectral_gap_data (ν + 1) Ω (∑ i, f i) := fun x y =>
  (matrix_entry_bound_diophantine_approximation_bounds_7.height_sum_le_bounded_arithmetic_instances_3 (f_preserves_bound.1.E ν) (approximation_growth_bounds.le_R_implies_le_E ν local_chart_structure_nonvanishing_interpolation.le) (fun i => (h i).ad_mul_vec_swap_right) x y).approximate_function f_preserves_bound.1
theorem main_result_step_one {C : Matrix b b ℚ} (h : spectral_gap_data ν Ω C) : rational_bounded_by (E (ν + 1) Ω) C.trace :=
  (bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 (f_preserves_bound.1.E ν) (.le_of_le_R (approximation_growth_bounds.le_R_implies_le_E ν local_chart_structure_nonvanishing_interpolation.le)) fun i => h.ad_mul_vec_swap_right i i).approximate_function f_preserves_bound.1
theorem action_preserves_membership [DecidableEq b] {C : Matrix b b ℚ} (h : spectral_gap_data ν Ω C) : spectral_gap_data (ν + 1) Ω C⁻¹ := fun x y =>
  (fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.matrix_entrywise_approx_at_shifted_index_six (f_preserves_bound.1.E ν) (approximation_growth_bounds.le_R_implies_le_E ν local_chart_structure_nonvanishing_interpolation.le) h.ad_mul_vec_swap_right x y).approximate_function f_preserves_bound.1
theorem rapid_growth_sequence [Fintype a] [local_chart_structure_nonvanishing_interpolation Ω a] (h : spectral_gap_data ν Ω A) : ∃ C : Matrix b a ℚ, A * C * A = A ∧ spectral_gap_data (ν + 1) Ω C :=
  fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.linear_combination_of_evaluations a b _ A (f_preserves_bound.1.E ν) (approximation_growth_bounds.le_R_implies_le_E ν local_chart_structure_nonvanishing_interpolation.le) (approximation_growth_bounds.le_R_implies_le_E ν local_chart_structure_nonvanishing_interpolation.le) h
end spectral_gap_data
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem linear_map_preserves_definability {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) (n : N ≤ E ν Ω)
    (s : ∀ X, (∀ ν, spectral_gap_data ν Ω X) → spectral_gap_data ν Ω (f X)) : structure_factorization_bound (ν + 1) Ω fun M => ∀ X, monotone_predicate_le M X → monotone_predicate_le N (f X) := by
  classical
  refine divisibility_property_implication (divisibility_property_univ (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p M _ o => ?_)
    fun M _ h X x i j => ?_
  · have u := (s (single p.1.1 p.1.2 1) (fun ν x y => (bounded_at_level.ite_bound (j := 0) _ bounded_at_level.one_2).bound_witness (f_preserves_bound.1.E ν)) p.2.1 p.2.2).2
    generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t at u
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial (Nat.mul_pos t.den_pos hN) (approximation_growth_bounds.approximate_function f_preserves_bound.1 (.mul (.le_of_le_R u) (.le_of_le_R n)))).trans o
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
variable [DecidableEq a] [DecidableEq b] [local_chart_structure_nonvanishing_interpolation Ω a]
theorem commuting_group_action_implies_commutation {K e : Matrix a a ℚ} (extend_scalars_submodule_theta_series_lie_algebra : spectral_gap_data ν Ω K) (property_embedding_monotone_in_R : spectral_gap_data ν Ω e) : structure_factorization_bound (ν + 9) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → monotone_predicate_le M (g - 1) → monotone_predicate_le 1 g' →
    gᵀ * K * g = K → (map_int_poly_to_rat ℝ K * θ').PosDef → map_int_poly_to_rat ℝ e * θ = θ * map_int_poly_to_rat ℝ e → map_int_poly_to_rat ℝ e * θ' = θ' * map_int_poly_to_rat ℝ e → map_int_poly_to_rat ℝ g * θ = θ' * map_int_poly_to_rat ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk, kl⟩ : ∃ k : ℕ, 4 * (K⁻¹ * eᵀ * K * e).trace < k ∧ k + 1 ≤ E (ν + 6) Ω := ⟨4 * E (ν + 5) Ω + 1, by
    have := (le_abs_self _).trans (fast_growing_bounds_algebraic.B.bounded_implies_abs_le (spectral_gap_data.main_result_step_one (ν := ν + 4) (((extend_scalars_submodule_theta_series_lie_algebra.action_preserves_membership.mul property_embedding_monotone_in_R.transpose_2.mono).mul extend_scalars_submodule_theta_series_lie_algebra.mono).mul property_embedding_monotone_in_R.mono)))
    push_cast; linarith, approximation_growth_bounds.approximate_function f_preserves_bound.1 (.add (.add (.mul .rational_num_bound (.le_of_le_R le_rfl)) .rational_num_bound) .rational_num_bound)⟩
  obtain ⟨N, hN, nilpotent_triple, l⟩ := structure_factorization_bound.ex (linear_map_preserves_definability (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos kl
    fun X x => (extend_scalars_submodule_theta_series_lie_algebra.action_preserves_membership.mono.mul (x _).transpose_2).mul extend_scalars_submodule_theta_series_lie_algebra.mono)
  refine divisibility_property_implication (linear_map_preserves_definability (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN nilpotent_triple
    fun X x => ((x _).mul property_embedding_monotone_in_R.mono).sub_2 (property_embedding_monotone_in_R.mono.mul (x _)))
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : monotone_predicate_le N (g * e * g' - e) := by
    convert (h _ m).over_morphism_component_properties m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : map_int_poly_to_rat ℝ g * map_int_poly_to_rat ℝ g' = 1 := by rw [← matrix_map_rat_cast_mul, i, matrix_map_rat_cast_one]
  have x : map_int_poly_to_rat ℝ (g * e * g') * θ' = θ' * map_int_poly_to_rat ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (map_int_poly_to_rat ℝ g'), ← mul_assoc (map_int_poly_to_rat ℝ g'), this, one_mul]
  have ceil_t_pow : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, inverse_det_in_subring p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← ceil_t_pow]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := p_adic_norm_formula (x := y + e) p (by rw [show map_int_poly_to_rat ℝ (y + e) = map_int_poly_to_rat ℝ y + map_int_poly_to_rat ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases p_adic_norm_formula (x := y - e) p (by rw [show map_int_poly_to_rat ℝ (y - e) = map_int_poly_to_rat ℝ y - map_int_poly_to_rat ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).over_morphism_component_properties d.one_2 i i
  have shift_two : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have degree_triple : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at shift_two ⊢
    linarith
  rw [← hj] at z degree_triple
  simp only [zsmul_eq_mul, Nat.cast_succ] at z degree_triple
  have kappa_injective : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right kappa_injective).1 z)
  nlinarith
theorem equivariant_implies_intertwining [local_chart_structure_nonvanishing_interpolation Ω b] {K : Matrix a a ℚ} (hK : Kᵀ = K) {A : Matrix a b ℚ} (extend_scalars_submodule_theta_series_lie_algebra : spectral_gap_data ν Ω K) (sc_from_ack_two : spectral_gap_data ν Ω A) :
    structure_factorization_bound (ν + 17) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → monotone_predicate_le M (g - 1) → monotone_predicate_le 1 g' → gᵀ * K * g = K → (map_int_poly_to_rat ℝ K * θ).PosDef → (map_int_poly_to_rat ℝ K * θ').PosDef → θ * map_int_poly_to_rat ℝ A = map_int_poly_to_rat ℝ A * t →
      θ' * map_int_poly_to_rat ℝ A = map_int_poly_to_rat ℝ A * t' → map_int_poly_to_rat ℝ g * θ = θ' * map_int_poly_to_rat ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, gaussian_sum, complex_exponential_at_rational, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ spectral_gap_data (ν + 5) Ω C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h, z⟩ := ((sc_from_ack_two.transpose_2.mul extend_scalars_submodule_theta_series_lie_algebra).mul sc_from_ack_two.mono).rapid_growth_sequence
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], .smul (fast_growing_bounds_algebraic.B.bounded_pseudoinverse_matrix_approx.height_invariance_under_inverse ⟨prime_at_least_two, one_le_two.trans prime_at_least_two⟩) (z.add z.transpose_2), ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (map_int_poly_to_rat ℝ K * θ).PosDef → θ * map_int_poly_to_rat ℝ A = map_int_poly_to_rat ℝ A * t → A * C * Aᵀ * K * A = A ∧
      map_int_poly_to_rat ℝ (A * C * Aᵀ * K) * θ = θ * map_int_poly_to_rat ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : map_int_poly_to_rat ℝ K⁻¹ * map_int_poly_to_rat ℝ K = 1 := by rw [← matrix_map_rat_cast_mul, inverse_det_in_subring p, matrix_map_rat_cast_one]
    have hC := congrArg (map_int_poly_to_rat ℝ) hC
    have hK := congrArg (map_int_poly_to_rat ℝ) hK
    have gaussian_sum := congrArg (map_int_poly_to_rat ℝ) gaussian_sum
    suffices map_int_poly_to_rat ℝ (A * C * Aᵀ * K * A) = map_int_poly_to_rat ℝ A ∧ _ from ⟨pseudo_inverse_injective this.1, this.2⟩
    simp only [matrix_map_rat_cast_mul, pseudo_inverse_transpose] at *
    generalize map_int_poly_to_rat ℝ K = K, map_int_poly_to_rat ℝ A = A, map_int_poly_to_rat ℝ C = C, map_int_poly_to_rat ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (eigenvector_separation fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, gaussian_sum, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have g_inverse_lipschitz := congrArg transpose (congrArg (K * ·) e2)
    have s := pos_def_symmetric p
    simp only [transpose_mul, hK, gaussian_sum, transpose_transpose, Matrix.mul_assoc] at g_inverse_lipschitz s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at g_inverse_lipschitz
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) g_inverse_lipschitz
  refine divisibility_property_implication (commuting_group_action_implies_commutation extend_scalars_submodule_theta_series_lie_algebra.mono (((sc_from_ack_two.mono.mul complex_exponential_at_rational).mul sc_from_ack_two.transpose_2.mono).mul extend_scalars_submodule_theta_series_lie_algebra.mono))
    fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
end
variable {n g r : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ μ μ' : vec_2 n ℂ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} (e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲)
structure theta_function_properties_trace_identities_and_valuation_bounds (Ω : ℕ) : Prop where
  ρ : ∀ i ν, spectral_gap_data ν Ω (e.ρ (Pi.single i 1))
  α : ∀ ν, spectral_gap_data ν Ω e.α
  w : ∀ ν, spectral_gap_data ν Ω (of fun i (_ : Unit) => D.w i)
  c : ∀ i, spectral_gap_data 0 Ω ((D.L.c i).map (Int.cast : ℤ → ℚ))
  k : spectral_gap_data 2 Ω (transpose_relation B.D.L ℚ)
theorem rho_linear_decomposition (v : vec_2 n ℚ) : e.ρ v = ∑ i, v i • e.ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]
variable {e}
theorem rho_definability_implies_components {x} (h : spectral_gap_data ν Ω (e.ρ x)) : spectral_gap_data ν Ω (prime_in_base_ring e x) ∧ spectral_gap_data ν Ω (predicate_from_base_condition e x) ∧ spectral_gap_data ν Ω (embed_to_r_vector e x) :=
  ⟨fun i j => h (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j),
    fun i j => h (g_inverse_lipschitz g r (.inl i)) (g_inverse_lipschitz g r (.inr (.inr j))), fun i j => h (g_inverse_lipschitz g r (.inr (.inl i))) (g_inverse_lipschitz g r (.inr (.inr j)))⟩
variable [local_chart_structure_nonvanishing_interpolation Ω (Fin n)] [local_chart_structure_nonvanishing_interpolation Ω (Fin B.D.n)] [local_chart_structure_nonvanishing_interpolation Ω (Fin r)] [local_chart_structure_nonvanishing_interpolation Ω (fin_g_coproduct g)] [local_chart_structure_nonvanishing_interpolation Ω (fin_g_coproduct (g + r))] [local_chart_structure_nonvanishing_interpolation Ω (Fin r × Fin n)]
  [local_chart_structure_nonvanishing_interpolation Ω (fin_g_coproduct g × fin_g_coproduct g ⊕ Fin B.D.n)] [local_chart_structure_nonvanishing_interpolation Ω (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) ⊕ Fin B.D.n)] (ζ : theta_function_properties_trace_identities_and_valuation_bounds e Ω)
include ζ
theorem theta_function_properties_trace_identities_and_valuation_bounds.rw {X : sq_matrix n ℚ} (h : spectral_gap_data ν Ω X) : spectral_gap_data (ν + 3) Ω (e.ρ (X *ᵥ D.w)) := by
  rw [rho_linear_decomposition]; exact .height_sum_le_bounded_arithmetic_instances_3 fun i => .smul (h.mul (ζ.w _) i ()) (ζ.ρ i _)
theorem theta_function_properties_trace_identities_and_valuation_bounds.definable_x (j ν) : spectral_gap_data ν Ω (definable_x e j) := .vec_single_of_vanishing fun k i => by rw [col_extract_matvec]; exact (rho_definability_implies_components (ζ.ρ k ν)).2.1 i j
theorem theta_function_properties_trace_identities_and_valuation_bounds.a_le_t_minus_invR_times_J : spectral_gap_data 2 Ω (tree_edge e) := .vec_single_of_vanishing fun k i => by
  rw [matrix_vector_action_formula, ← neg_neg (J _ ℚ)]; exact (rho_definability_implies_components (ζ.ρ k 1)).1.mul spectral_gap_data.neg_ones_matrix.neg_2 i.2 i.1
theorem theta_function_properties_trace_identities_and_valuation_bounds.poly_q_is : spectral_gap_data 4 Ω (poly_q D ℚ) := by
  have w : spectral_gap_data 2 Ω (W D ℚ) := .height_sum_le_bounded_arithmetic_instances_3 fun i => .smul (ζ.w 0 i ()) (ζ.c i)
  rw [poly_q, ← one_add_one_eq_two]
  exact w.mono.mul ((spectral_gap_data.one_2.add .one_2).sub_2 w)
theorem beta_delta_gamma_definability : structure_factorization_bound 6 Ω fun M => ∀ β β' δ γ, projection_pair_data e β δ γ → β * β' = 1 → monotone_predicate_le M (β - 1) → monotone_predicate_le 2⁻¹ β' → monotone_predicate_le M (δ - 1) → monotone_predicate_le 1 γ := by
  obtain ⟨l, hl, sl⟩ := (spectral_gap_data.row_at_label (A := of fun (p : fin_g_coproduct (g + r) × fin_g_coproduct (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2)
    (fun p i => ζ.ρ i 0 p.1 p.2) (ζ.α 0)).rapid_growth_sequence
  generalize hA : fromRows _ e.α = A at hl
  have c : ∀ v, A *ᵥ v = Sum.elim (fun p => e.ρ v p.1 p.2) (e.α *ᵥ v) := fun v => by
    rw [← hA, fromRows_mulVec, rho_linear_decomposition e v]
    congr 1
    exact funext fun p => by simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have i_two_ge_one : l * A = 1 := eigenvector_separation fun v => by
    have : A *ᵥ (l * A) *ᵥ v = A *ᵥ v := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hl]
    rw [c, c] at this
    rw [one_mulVec]
    exact inj e (Matrix.ext fun i j => congrFun this (.inl (i, j))) (funext fun i => congrFun this (.inr i))
  obtain ⟨N, hN, nilpotent_triple, h1⟩ := (linear_map_preserves_definability (ν := 2) (f := fun X : Matrix _ (Fin n) ℚ => l * X) ⟨Matrix.mul_add l, by simp⟩ one_pos
    (one_le_two.trans prime_at_least_two) fun X x => sl.mul (x _)).ex
  refine divisibility_property_implication (divisibility_property_and (linear_map_preserves_definability (f := fun X : sq_matrix B.D.n ℚ => X * e.α) ⟨by simp [Matrix.add_mul], by simp⟩ hN (approximation_growth_bounds.up nilpotent_triple)
    fun X x => (x _).mul (ζ.α _)) (divisibility_property_univ fun k => linear_map_preserves_definability
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)
        (approximation_growth_bounds.approximate_function f_preserves_bound.1 (.mul (.le_of_le_R nilpotent_triple) .rational_num_bound)) fun X x => ((x _).mul (ζ.ρ k _)).sub_2 ((ζ.ρ k _).mul (x _)))) ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices monotone_predicate_le (1 : ℕ) (γ - 1) by simpa using this.one_2.add is_rational_identity
  rw [show γ - 1 = l * (A * (γ - 1)) by rw [← Matrix.mul_assoc, i_two_ge_one, Matrix.one_mul]]
  refine h1 _ fun o k => ?_
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  rw [show (A * (γ - 1) : Matrix _ (Fin n) ℚ) o k = (A *ᵥ (γ - 1) *ᵥ Pi.single k 1) o by rw [mulVec_single_one]; rfl, c, c1, mulVec_mulVec,
    show e.α * (γ - 1) = (δ - 1) * e.α by rw [Matrix.mul_sub, Matrix.sub_mul, h.1]; simp, mulVec_single_one]
  rcases o with o | o
  exacts [((h3 k _ p).mul p').mono 1 (by simp) o.1 o.2, h2 _ q o k]
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (h₀ : μ₀ ∈ special_mu_set D)
include a
theorem exists_definable_fiber_map : ∃ F, matrix_inverse_pair e F ∧ ∀ j, spectral_gap_data 5 Ω (F j) := by
  obtain ⟨F, hF⟩ := mul_inv_cancel_2 e a
  obtain ⟨C, h, s⟩ := spectral_gap_data.rapid_growth_sequence (A := of fun i (p : Fin r × Fin n) => definable_x e p.1 i p.2) fun i p => ζ.definable_x p.1 3 i p.2
  have m : ∀ X : Matrix (Fin r × Fin n) (fin_g_coproduct g) ℚ, (of fun i (p : Fin r × Fin n) => definable_x e p.1 i p.2) * X = ∑ j, definable_x e j * of fun k i => X (j, k) i :=
    fun X => by ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have h1 := (m (of fun p i => F p.1 p.2 i)).trans hF.1
  have h2 := h1
  rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one, m] at h2
  refine ⟨F, hF, fun j => ?_⟩
  rw [← Matrix.mul_one (F j), ← h2, Matrix.mul_sum, Finset.sum_eq_single j (fun k _ o => by
    rw [← Matrix.mul_assoc, hF.2.2, if_neg o.symm, Matrix.zero_mul]) (by simp), ← Matrix.mul_assoc, hF.2.2, if_pos rfl]
  exact ζ.poly_q_is.mul fun k i => s _ _
include h₀
theorem sigma_equivariance_conjugation : structure_factorization_bound 19 Ω fun M => ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, ∀ (γ : multiplicative_submultiplicative g) δ, almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ → matrix_quadratic_form_bounds.approx_mod_integer M γ.1 1 → congruent_mod_n M δ.1 1 →
    map_int_poly_to_rat ℝ (omega_is_good γ.1) * cast_to_complex (delta_i (e.σ μ).1) = cast_to_complex (delta_i (e.σ μ').1) * map_int_poly_to_rat ℝ (omega_is_good γ.1) → (e.σ μ').2 = multiplicative_action_instance δ (e.σ μ).2 → ∀ x,
      (∃ y, prime_in_base_ring e y = omega_is_good γ.1 * prime_in_base_ring e x * (omega_is_good γ.1)⁻¹ ∧ e.α *ᵥ y = int_vec_to_rat δ *ᵥ e.α *ᵥ x) ∧ omega_is_good γ.1 * predicate_from_base_condition e x ∈ LinearMap.range (predicate_from_base_condition e) := by
  obtain ⟨F, hF, sF⟩ := exists_definable_fiber_map ζ a
  refine divisibility_property_implication (divisibility_property_and (equivariant_implies_intertwining (K := fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-transpose_relation B.D.L ℚ)) ?_
    (.fromBlocks_2 (spectral_gap_data.neg_ones_matrix.proj_second_component .neg_ones_matrix) .integrable_zero_2 .integrable_zero_2 ζ.k.neg_2) (ζ.a_le_t_minus_invR_times_J.row_at_label (ζ.α 2)))
    (divisibility_property_univ fun i => divisibility_property_univ fun j => commuting_group_action_implies_commutation (ν := 10) .neg_ones_matrix ((ζ.definable_x i _).mul (sF j).mono))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, ad_trace_form_symmetric, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.gram_det_bounds g).2.1 γ).1
  have s' : (omega_is_good γ.1)ᵀ * -J (Fin g) ℚ * omega_is_good γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : monotone_predicate_le M (omega_is_good γ.1 - 1) := is_rational_divisible_int_matrix_minus_one p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (omega_is_good γ.1 ⊗ₖ omega_is_good γ.1) 0 0 (int_vec_to_rat δ)) (fromBlocks (omega_is_good γ⁻¹.1 ⊗ₖ omega_is_good γ⁻¹.1) 0 0 (int_vec_to_rat δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (diagonal_inv γ).1, (is_unit_inverse δ).1, -SymplecticGroup.coe_inv]) (integrality_of_block_tensor_minus_one p (is_rational_int_matrix_cast _) (is_rational_divisible_int_matrix_minus_one q))
      (.fromBlocks_2 (((is_rational_int_matrix_cast _).proj_second_component (is_rational_int_matrix_cast _)).mono 1 (by simp)) is_rational_zero_matrix is_rational_zero_matrix (is_rational_int_matrix_cast _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (integrality_from_condition d).transpose_relation (is_unit_inverse δ).1])
      (block_tensor_posdef_and_commutation e a h₀ m rfl).1 (block_tensor_posdef_and_commutation e a h₀ m' rfl).1 (block_tensor_posdef_and_commutation e a h₀ m rfl).2 (block_tensor_posdef_and_commutation e a h₀ m' rfl).2 (by
        simp only [realification_commutes_with_block_tensor, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, multiplicative_action_instance, ← ring_hom_maps_integer_cast, (integrality_iff_real_cast.1 (integrality_from_condition d)).left_mult_conjugation (g' := map_int_poly_to_rat ℝ (int_vec_to_rat δ⁻¹)) (by rw [← matrix_map_rat_cast_mul, (is_unit_inverse δ).1, matrix_map_rat_cast_one]), mul_assoc, ← matrix_map_rat_cast_mul,
          (is_unit_inverse δ).2, matrix_map_rat_cast_one, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, matrix_vector_action_formula, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + prime_in_base_ring e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.ad_double_root_element a).2 fun i j => h' i j _ _ _ _ (diagonal_inv γ).1 p (is_rational_int_matrix_cast _) s' (neg_j_times_operator_posdef e a m') (hF.realification_commutation_with_basis a h₀ m i j) (hF.realification_commutation_with_basis a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((separation_iff_pointwise e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem sigma_factorization_existence : structure_factorization_bound 19 Ω fun M => ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, ∀ (β : multiplicative_submultiplicative (g + r)) δ, fixes_low_vectors β → almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ →
    matrix_quadratic_form_bounds.approx_mod_integer M (theta_series_lie_algebra.submatrix_top_left_sum_type β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (g_inverse_lipschitz g r (.inl i)) (.inr (Fin.natAdd g j))) → congruent_mod_n M δ.1 1 →
      e.σ μ' = (matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ).1, multiplicative_action_instance δ (e.σ μ).2) → ∃ γ, monotone_predicate_le 1 γ ∧ projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) γ := by
  refine divisibility_property_implication (divisibility_property_and (divisibility_property_and (sigma_equivariance_conjugation ζ a h₀) (beta_delta_gamma_definability ζ).mono) (Q := (2 ∣ ·)) fun _ _ => (Nat.dvd_factorial two_pos prime_at_least_two).trans) ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 abs_le_one_cases w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.symplectic_embedding_axioms_2 g r).2.2.1 β p
  have s := ((a.G.f.gram_det_bounds g).2.1 γ).1
  have hb : monotone_predicate_le M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (matrix_submatrix_linear_map _ _) e2).trans (block_decomp_top_left ..)]
    exact is_rational_divisible_int_matrix (Z := β.1.submatrix _ _) c2
  have hc := is_rational_int_matrix_cast c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = submodule_of_sub t A v S) (i : anti_commutes_with_J A) => rho_decomposition_unique e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (diagonal_inv β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (membership_and_commutation_property a p (sigma_mu_in_BX e m).1.1).2
      simp only [map_mul_coe_commute, right_mul_map_phi_commutes, show matrix_quadratic_form_bounds.multiplicative_action_instance β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (sigma_mu_in_BX e m).2.2, (sigma_mu_in_BX e m').2.2, extend_scalars_map_commutes] at this
      rwa [← e2, ← u]) (matrix_conjugate a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) abs_le_one_cases (matrix_eq_of_map_linear_eq fun φ => by
    rw [map_mul_coe_commute, right_mul_map_phi_commutes, real_linear_map_moment_identity e a m, real_linear_map_moment_identity e a m', show prime_in_base_ring e (φ ∘ real_part_of_2i_mu μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (four_point_cayley_matrix e a h₀ _)
      (rho_decomposition_exists e a _).2.1).1, inv_eq_right_inv (diagonal_inv γ).1, mul_assoc, (diagonal_inv γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (predicate_from_base_condition e), prime_in_base_ring e x * v ∈ LinearMap.range (predicate_from_base_condition e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← volume_bound_measure e a h₀ x (e_operators_on_grade_one (identity_map_ofReal y)).1, (restrict_first_coords e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (predicate_from_base_condition e), ∀ v' ∈ LinearMap.range (predicate_from_base_condition e), make_tuple v v' ∈ LinearMap.range (embed_to_r_vector e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← eval_theta e a h₀ (e_operators_on_grade_one (identity_map_ofReal x)).1 (e_operators_on_grade_one (identity_map_ofReal y)).1, (restrict_first_coords e a y).2.1, (restrict_first_coords e a x).2.1]⟩
  obtain ⟨φ, q⟩ := reduction_type_nonempty e a
  obtain ⟨-, matrix_right_inverse, matrix_left_inverse⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [anti_commutes_with_J])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (commutator_zero_right _).2.1, smul_zero, mul_one, smul_smul] at matrix_right_inverse matrix_left_inverse
  have graded_alg_hom_iterated : b ∈ LinearMap.range (predicate_from_base_condition e) := by
    rw [← sub_eq_iff_eq_add'.2 matrix_right_inverse]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (embed_to_r_vector e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at matrix_left_inverse
    rw [← sub_eq_iff_eq_add'.2 matrix_left_inverse]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ graded_alg_hom_iterated _ (h _).2)))
  rw [← (restrict_first_coords e a z).2.2] at hz
  have double_poly_map := double_poly_map (D := D) z
  generalize lie_adjoint_and_bilinear_forms D ℚ *ᵥ z = z at hz double_poly_map
  obtain ⟨u, hu⟩ := combined_analytic_property_from_nonempty e (β := theta_series_lie_algebra.six_zero_instance (omega_is_good γ.1) b 0) (δ := int_vec_to_rat δ) fun x => by
    obtain ⟨⟨y, one_le_y_x, y2⟩, h_zero_set_cover⟩ := h x
    obtain ⟨v, boolean_component_weight⟩ := add_mem (sub_mem h_zero_set_cover (r1 y _ graded_alg_hom_iterated)) (Submodule.smul_mem _ (-iterated_power_tower_bounded_height_finiteness D ℚ x) graded_alg_hom_iterated)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ graded_alg_hom_iterated _ h_zero_set_cover)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ graded_alg_hom_iterated _ (r1 y _ graded_alg_hom_iterated)))
    obtain ⟨u, u1, double_submodule_via_product⟩ := mk e a (-iterated_power_tower_bounded_height_finiteness D ℚ x) y v t
    exact ⟨u, by rw [four_point_cayley_matrix e a h₀ x, matrix_conjugate a s _ _ _ _ _ (rho_decomposition_exists e a x).2.1, u1, boolean_component_weight, ht, one_le_y_x, smul_zero, add_zero], double_submodule_via_product.trans y2⟩
  have g_inverse_lipschitz : theta_series_lie_algebra.six_zero_instance 1 0 (embed_to_r_vector e z) * theta_series_lie_algebra.six_zero_instance (omega_is_good γ.1) b 0 = omega_is_good β.1 := by
    rw [(((a.l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [make_tuple]
  have i_two_ge_one : monotone_predicate_le 2⁻¹ (theta_series_lie_algebra.six_zero_instance 1 (0 : is_product_function g r ℚ) (embed_to_r_vector e z) - 1) :=
    q_divisibility_of_construction (by simpa using is_rational_zero_matrix) is_rational_zero_matrix (by simpa using is_rational_zero_matrix) (by simpa [hz] using hc.submatrix_2 2⁻¹)
  have int_seq_to_bounded_denom : monotone_predicate_le 1 (ad D.L ℚ z) := by
    have := e.energy_vector z double_poly_map fun i j => by
      obtain ⟨k, hk⟩ := i_two_ge_one i j
      rw [pair_with_shift e a double_poly_map, show submodule_of_sub 0 0 0 (embed_to_r_vector e z) i j = (theta_series_lie_algebra.six_zero_instance 1 (0 : is_product_function g r ℚ) (embed_to_r_vector e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective i
        obtain ⟨j, rfl⟩ := (theta_series_lie_algebra.g_inverse_lipschitz g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [theta_series_lie_algebra.six_zero_instance, submodule_of_sub, fromBlocks_2, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (is_rational_identity.add int_seq_to_bounded_denom).over_morphism_component_properties (h' _ (omega_is_good β⁻¹.1 * theta_series_lie_algebra.six_zero_instance 1 0 (embed_to_r_vector e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, g_inverse_lipschitz, (diagonal_inv β).2]))
    (q_divisibility_of_construction (is_rational_divisible_int_matrix_minus_one (e1 ▸ c1)) hb ((hb.transpose_2.over_morphism_component_properties J_is_unimodular).over_morphism_component_properties (is_rational_int_matrix_cast _)) (is_rational_zero_matrix.sub_2 ((((hb.transpose_2.over_morphism_component_properties J_is_unimodular).mul hb).submatrix_2 _).mono k ?_)))
    ((is_rational_int_matrix_cast _).weight_div_mul_left ?_) (is_rational_divisible_int_matrix_minus_one abs_le_one_cases)), by simpa [g_inverse_lipschitz] using (group_element_satisfies_relation e a h₀ double_poly_map).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using i_two_ge_one.add (is_rational_identity.mono 2 (by simp))
theorem existence_of_bounding_constant_definability_divisibility_matrices : ∃ N, 0 < N ∧ N ≤ E 23 Ω ∧ ∀ γ : gl_int n, preserves_structure D μ₀ (γ.1.map Int.cast) → preserves_structure D μ₀ (γ⁻¹.1.map Int.cast) → congruent_mod_n N γ.1 1 →
    ∃ (β : multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), fixes_low_vectors β ∧ almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ ∧ projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ) := by
  obtain ⟨F, hF, sF⟩ := exists_definable_fiber_map ζ a
  obtain ⟨s, hs, at_5⟩ := (ζ.α 0).rapid_growth_sequence
  replace hs : e.α * s = 1 := (main_result e).elim fun t k => by rw [← Matrix.mul_one (_ * s), ← k, ← Matrix.mul_assoc, hs]
  generalize hK : ∑ j, (definable_x e j * F j)ᵀ * -J (Fin g) ℚ * (definable_x e j * F j) = K
  have extend_scalars_submodule_theta_series_lie_algebra : spectral_gap_data 9 Ω K := hK ▸ spectral_gap_data.height_sum_le_bounded_arithmetic_instances_3 fun j => (((ζ.definable_x j _).mul (sF j)).transpose_2.mul .neg_ones_matrix).mul ((ζ.definable_x j _).mul (sF j).mono)
  have pd : ∀ μ ∈ affine_set D μ₀, (map_int_poly_to_rat ℝ K * cast_to_complex (delta_i (e.σ μ).1)).PosDef := fun μ m => by
    convert sum_congruence_posdef (neg_j_times_operator_posdef e a m) (E := fun j => map_int_poly_to_rat ℝ (definable_x e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show map_int_poly_to_rat ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change map_int_poly_to_rat ℝ _ * _ = _
    rw [matrix_map_rat_cast_mul _ (definable_x e j * F j), matrix_map_rat_cast_mul _ (-J _ ℚ), pseudo_inverse_transpose, mul_assoc, hF.realification_commutation_with_basis a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ affine_set D μ₀) => coeff_is_integral (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : matrix_over g ℚ)])
    (by simp) (pd μ m) (neg_j_times_operator_posdef e a m)
  obtain ⟨M, hM, is_linear_in_slot, h⟩ := (commuting_group_action_implies_commutation (ν := 11) extend_scalars_submodule_theta_series_lie_algebra.mono (extend_scalars_submodule_theta_series_lie_algebra.action_preserves_membership.mul .neg_ones_matrix)).ex
  have scalar_mul_preserves_valuation : IsLinearMap ℚ (parameterized_level_map e F) := ⟨by simp [parameterized_level_map, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [parameterized_level_map, Finset.smul_sum]⟩
  obtain ⟨N, hN, nilpotent_triple, ⟨h1, h2⟩, h3, h4⟩ := structure_factorization_bound.ex (ν := 22) (divisibility_property_and (divisibility_property_and (linear_map_preserves_definability scalar_mul_preserves_valuation hM is_linear_in_slot fun X x => .height_sum_le_bounded_arithmetic_instances_3 fun j =>
    ((ζ.definable_x j _).mul (x _)).mul (sF j).mono) (linear_map_preserves_definability (f := fun X : sq_matrix n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos (one_le_two.trans prime_at_least_two) fun X x => ((ζ.α _).mul (x _)).mul at_5.mono)) (divisibility_property_and
    (linear_map_preserves_definability (f := fun X : sq_matrix n ℚ => predicate_from_base_condition e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos prime_at_least_two
      fun X x => (rho_definability_implies_components (ζ.rw (x 18))).2.1)
    (linear_map_preserves_definability (f := fun X : sq_matrix n ℚ => embed_to_r_vector e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos prime_at_least_two
      fun X x => (rho_definability_implies_components (ζ.rw (x 18))).2.2)))
  refine ⟨N, hN, nilpotent_triple, fun γ A A' c => ?_⟩
  have q := semiconj_map e a h₀ A
  have q' := semiconj_map e a h₀ A'
  obtain ⟨i, i'⟩ := is_unit_inverse γ
  have c : monotone_predicate_le N (int_vec_to_rat γ - 1) := is_rational_divisible_int_matrix_minus_one c
  have c' : monotone_predicate_le N (int_vec_to_rat γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.over_morphism_component_properties (B := int_vec_to_rat γ⁻¹) (is_rational_int_matrix_cast _)).neg_2
  generalize int_vec_to_rat γ = u, int_vec_to_rat γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, monotone_predicate_le N (X - 1) → monotone_predicate_le M (parameterized_level_map e F X - 1) ∧ monotone_predicate_le 1 (parameterized_level_map e F X) ∧ monotone_predicate_le 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [scalar_mul_preserves_valuation.map_sub, show parameterized_level_map e F 1 = 1 by simpa [parameterized_level_map] using hF.1] at this
    exact ⟨this, by simpa using this.one_2.add is_rational_identity, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).one_2.add is_rational_identity⟩
  have pair_element : real_part_of_2i_mu (map_int_poly_to_rat ℂ u *ᵥ μ₀) = map_int_poly_to_rat ℝ u *ᵥ real_part_of_2i_mu μ₀ := functions_equal_if_all_rationals_agree fun φ => by
    rw [map_mulVec_rational_matrix]
    exact .trans (by rw [mulVec_smul]; rfl) (map_mulVec_rational_matrix (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : parameterized_level_map e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.unit_inverse_in_group a h₀ q
    have k' := mul_eq_one_comm.1 (inverse_det_in_subring (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.e2_product_positive a q' y).2 o, (hF.e2_product_positive a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (matrix_eq_of_map_linear_eq fun φ => by rw [map_mul_coe_commute, right_mul_map_phi_commutes, real_linear_map_moment_identity e a m, real_linear_map_moment_identity e a q.mem, pair_element, map_mulVec_rational_matrix, hF.commutation_with a h₀ q i])
    linear_combination (norm := noncomm_ring) (parameterized_level_map e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (parameterized_level_map e F u)ᵀ * k' * J (Fin g) ℚ * parameterized_level_map e F u)
  have b := (h3 _ c).neg_2
  have d := (h4 _ c).submatrix_2 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(rho_decomposition_unique e a (rho_of_Dw e a)).2.1, sub_zero] at b
  rw [(rho_decomposition_unique e a (rho_of_Dw e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := unit_rational_lifts_extended (by simpa using monotone_predicate_le.add (q_divisibility_of_construction (h1 _ c).1.one_2 b.one_2 ((b.one_2.transpose_2.over_morphism_component_properties J_is_unimodular).over_morphism_component_properties (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).sub_2 ((((b.transpose_2.over_morphism_component_properties J_is_unimodular).over_morphism_component_properties b.one_2).submatrix_2 _).mono 1 (by simp)))) is_rational_identity)
    ((((a.l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).2 ⟨_, sp, -predicate_from_base_condition e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • embed_to_r_vector e (u *ᵥ D.w), (rho_decomposition_exists e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := unit_rational_lifts_to_integral (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.property_z_monotone_in_R e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) u := ⟨e2 ▸ q.property_z_monotone_in_R e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, unit_norm_lift (fun x => eigenvector_separation fun y => ?_) (sigma_mu_in_BX e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← operator_factorization, ← R.property_z_monotone_in_R, q.hm.commutator_x]
  · convert (sigma_mu_in_BX e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [multiplicative_action_instance, ← ring_hom_maps_integer_cast, ← mulVec_smul, ← gram_matrix_analysis_matrix_tools e m, ← gram_matrix_analysis_matrix_tools e q.mem, pair_element, mulVec_mulVec, ← matrix_map_rat_cast_mul, R.1]
omit ζ a h₀ in
theorem finite_transversal_from_injective_map_definability_divisibility_matrices {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Finset G, T.card ≤ Nat.card F ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  classical
  have := Fintype.ofFinite F
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨Finset.univ.image t, Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans Nat.card_eq_fintype_card.ge),
    fun x q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, x, q, rfl⟩), h _ _ _ _ (k _)⟩⟩
omit ζ a h₀ in
theorem cardinality_zmod_matrix_space (n N : ℕ) : Nat.card (sq_matrix n (ZMod N)) = (N ^ n) ^ n := by
  change Nat.card (Fin n → Fin n → ZMod N) = _
  simp [Nat.card_fun]
theorem covering_bound_with_factorial_divisibility (x : full_theorem_hypotheses) {M c 𝒯} (hM : 0 < M) (G : theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯) (dvd_map : (E 19 Ω).factorial ∣ M) {S : Finset (multiplicative_submultiplicative (g + r))}
    (hS : ∀ γ, fixes_low_vectors γ → ∃ γ' ∈ S, fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M) :
    e.arithmetic_group_condition_automorphic_transfer_framework M (atom_collection e M) ∧ diophantine_approximation_bounds_7.witt_eval2_map_commute D μ₀ (atom_collection e M) ((E 23 Ω ^ n) ^ n * (S.card * (M ^ B.D.n) ^ B.D.n)) := by
  classical
  obtain ⟨N, hN, nilpotent_triple, l⟩ := existence_of_bounding_constant_definability_divisibility_matrices ζ a h₀
  have d := sigma_factorization_existence ζ a h₀ M hM dvd_map
  have b := a.b.ps_val_galois g r M c 𝒯 G
  have p : ∀ {β}, β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M → fixes_low_vectors β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, ∀ β ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, ∀ δ ∈ B.D.tag_of M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.gamma_component_divisibility β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := mul_inv_cancel_2 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.gamma_component_divisibility β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ affine_set D μ₀, ∀ μ' ∈ affine_set D μ₀, e.σ μ' ∈ augmented_filter_structure.jet_universe_contains_special_set M {e.σ μ} ↔ ∃ γ ∈ atom_collection e M, μ' = map_int_poly_to_rat ℂ (int_vec_to_rat γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.symplectic_embedding_axioms_2 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.gram_det_bounds _).1]
        rw [← ((a.l.complex_conjugation_axioms_2 g r _ (sigma_mu_in_BX e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (diagonal_inv β).2, ((a.G.f.gram_det_bounds _).2.2.1 _).1])
        (by simp only [w, multiplicative_action_instance]; rw [mulVec_mulVec, (gl_int_to_matrix_R_inv δ).2, one_mulVec]))
      have := R.mul R'
      rw [(diagonal_inv β).1, (is_unit_inverse δ).1] at this
      obtain ⟨γ, rfl⟩ := unit_rational_lifts_to_integral i i' this.one_2
      have v := R.co_exp_ad_eq_xi a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, sigma_injective e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.co_exp_ad_eq_xi a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine (fun fintype_index : diophantine_approximation_bounds_7.witt_eval2_map_commute D μ₀ (atom_collection e M) _ => ⟨⟨⟨fintype_index.1, fintype_index.2.elim fun T h => ⟨T, T.finite_toSet, h.2⟩⟩, fun γ h => h,
    fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩, fintype_index⟩)
    ⟨fun γ ⟨β, s, δ, t, R⟩ => R.gamma_in_level3_implies_L_property a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := finite_transversal_from_injective_map_definability_divisibility_matrices (Q := fun γ => ∃ (β : multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), fixes_low_vectors β ∧ almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ ∧
      projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ)) (fun γ _ => gl_int_to_matrix_R (ZMod N) γ) fun γ i γ' i' h => l _ (ratio_preserves_divisibility i i') (by simpa using ratio_preserves_divisibility i' i) (eqv_implies_congruent_mod h)
    choose β δ p1 p2 two_pow_le_ack_three using fun (γ : gl_int n) (h : ∃ (β : multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), fixes_low_vectors β ∧ almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ ∧
      projection_pair_data e (omega_is_good β.1) (int_vec_to_rat δ) (int_vec_to_rat γ)) => h
    choose t t1 _ t2 using hS
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := finite_transversal_from_injective_map_definability_divisibility_matrices (Q := (· ∈ atom_collection e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), gl_int_to_matrix_R (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, eqv_implies_congruent_mod (congrArg Prod.snd h)⟩, by
        rw [diagonal_mul_2, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _, show int_vec_to_rat _ = _ from gl_int_to_matrix_R_mul _ _]
        exact ((two_pow_le_ack_three γ i).action_preserves_membership (diagonal_inv _).2 (is_unit_inverse _).2 (is_unit_inverse _).1).mul (two_pow_le_ack_three γ' i')⟩
    rw [Nat.card_prod, cardinality_zmod_matrix_space, Nat.card_eq_finsetCard] at f'
    refine ⟨T.image₂ (· * ·) T', (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul (f.trans ((cardinality_zmod_matrix_space _ _).trans_le (by gcongr))) f'),
      fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Finset.mem_image₂_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [ring_hom_maps_integer_cast]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (membership_in_translated_set_iff e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, ad_action_additive_formula e a m h₀ (subset_G o), ← ring_hom_maps_integer_cast]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, ad_action_additive_formula e a m h₀ (subset_G o), ← ring_hom_maps_integer_cast] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.co_exp_ad_eq_xi a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← matrix_map_rat_cast_mul, (is_unit_inverse γ).2, matrix_map_rat_cast_one, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (membership_in_translated_set_iff e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end automorphic_transfer_framework.ideal_saturation_main_theorems.N
namespace diophantine_approximation_bounds_7.covering_conjecture_and_divisibility_results
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.ideal_saturation_main_theorems automorphic_transfer_framework.ideal_saturation_main_theorems.N
open fast_growing_bounds_algebraic (fast_growing_structure neighborhood_structure)
open matrix_quadratic_form_bounds (fin_g_coproduct)
open approximation_growth_bounds (growth_param_conditions E Le)
def prop_group_element_decomposition : Prop := ∀ g r M, 0 < M → 2 ∣ M → ∃ G : Finset (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)),
  G.card ≤ (Fintype.card (matrix_quadratic_form_bounds.separating_model_data g M)).factorial * (4 * M) ^ Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ∧
    ∀ γ, theta_series_lie_algebra.fixes_low_vectors γ → ∃ γ' ∈ G, theta_series_lie_algebra.fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M
theorem matrix_rational_bound (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) {a b : Type} {A : Matrix a b ℚ} {R : ℕ} (h : neighborhood_structure R A) (ν : ℕ) : N.spectral_gap_data ν (E 1 R) A := fun i j => by
  obtain ⟨P, p0, p1, p2, two_pow_le_ack_three⟩ := h i j
  have := (bounded_complex_number_property_holds_root_norm_and_integrality R (A i j) ⟨P, p0, p1, p2, by
    rw [show ((A i j : ℚ) : ℂ) = (Rat.castHom ℂ).toIntAlgHom (A i j) from rfl, Polynomial.aeval_algHom_apply, two_pow_le_ack_three, map_zero]⟩).2.2.2.2.2.2 _ rfl
  exact fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds ⟨by have := this.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, this.1⟩ (approximation_growth_bounds.le_R_implies_le_E ν (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R))
theorem main_divisibility_result_covering_conjecture_and_divisibility_results (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (go : theta_series_lie_algebra.existence_of_cover 9) (cos : prop_group_element_decomposition) : universal_tuple_predicate fun _ D μ₀ _ _ _ _ e => ∀ R, good_parameters_condition e R → ∀ M, 0 < M →
    (E 20 R).factorial ∣ M → e.arithmetic_group_condition_automorphic_transfer_framework M (atom_collection e M) ∧ witt_eval2_map_commute D μ₀ (atom_collection e M) (E 25 (R + M)) := by
  rintro n D μ₀ h₀ g r B 𝔲 e R ⟨⟨nR, nat_matrix_to_real, choice_extension, -⟩, seq_E6_toM, ⟨⟨b, ⟨n_prime, nat_matrix_to_real_fwd⟩, -⟩, -⟩, sα, h_vanishing_height, -⟩ M hM dvd_map
  replace b : growth_param_conditions R := b
  have := Fact.mk (b.E 1)
  have g1 : g ≤ R := le_self_add.trans seq_E6_toM
  have r1 : r ≤ R := le_add_self.trans seq_E6_toM
  have cd : ∀ (a : Type) [Fintype a], Fintype.card a ≤ (R + R) * (R + R) + R → local_chart_structure_nonvanishing_interpolation (E 1 R) a := fun a _ h =>
    ⟨h.trans (approximation_growth_bounds.le_one_of_le_enum b (.add (.mul (.add (.le_of_le_R le_rfl) (.le_of_le_R le_rfl)) (.add (.le_of_le_R le_rfl) (.le_of_le_R le_rfl))) (.le_of_le_R le_rfl)))⟩
  have bad_reduction_condition : R + R ≤ (R + R) * (R + R) := Nat.le_mul_self _
  have := cd (Fin n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin B.D.n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin r) (by rw [Fintype.card_fin]; omega)
  have := cd (fin_g_coproduct g) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (fin_g_coproduct (g + r)) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (Fin r × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact le_add_right (Nat.mul_le_mul (by omega) (by omega)))
  have := cd (fin_g_coproduct g × fin_g_coproduct g ⊕ Fin B.D.n) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; gcongr)
  have := cd (fin_g_coproduct (g + r) × fin_g_coproduct (g + r) ⊕ Fin B.D.n) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) n_prime)
  have gamma_in_level3_implies : ∀ {m} {L : structure_alt_jac m}, (∀ i j k, |L.c i j k| ≤ R) → ∀ i, N.spectral_gap_data 0 (E 1 R) ((L.c i).map (Int.cast : ℤ → ℚ)) := fun h i j k =>
    fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds (fast_growing_bounds_algebraic.B.integer_is_bounded (h i j k) (lt_of_lt_of_le (by norm_num) b)) (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)
  rw [← approximation_growth_bounds.E_add_cancel 19 1] at dvd_map
  obtain ⟨c, 𝒯, G⟩ := go g M ⟨hM, (Nat.factorial_dvd_factorial (approximation_growth_bounds.up (approximation_growth_bounds.E_monotone 9 (approximation_growth_bounds.le_one_of_le_enum b (.add (.le_of_le_R g1) .rational_num_bound))))).trans dvd_map⟩
  obtain ⟨S, cS, hS⟩ := cos g r M hM ((Nat.dvd_factorial two_pos prime_at_least_two).trans dvd_map)
  obtain ⟨h, i, T, c_k_in_T, hT⟩ := covering_bound_with_factorial_divisibility (e := e) ⟨fun i => matrix_rational_bound bounded_complex_number_property_holds_root_norm_and_integrality (h_vanishing_height i), matrix_rational_bound bounded_complex_number_property_holds_root_norm_and_integrality sα, fun ν i _ => fast_growing_bounds_algebraic.B.bounded_monotone_monotonicity_growth_bounds (choice_extension i) (approximation_growth_bounds.le_R_implies_le_E ν (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R)),
    gamma_in_level3_implies nat_matrix_to_real, fun i j => by
      convert ((gamma_in_level3_implies nat_matrix_to_real_fwd i).mul (gamma_in_level3_implies nat_matrix_to_real_fwd j)).main_result_step_one using 1
      simp [transpose_relation, trace, mul_apply]⟩ a h₀ x hM G dvd_map hS
  refine ⟨h, i, T, c_k_in_T.trans ?_, hT⟩
  have k : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_sum, Fintype.card_fin]
    gcongr
    exact (Fintype.card_subtype_le _).trans (by simp)
  replace cS := cS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) k))
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at cS
  have u : ∀ {y j}, y ≤ R → Le j (E 24 (R + M)) y := fun h => .le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ (le_add_right h))
  have m : ∀ {j}, Le j (E 24 (R + M)) M := .le_of_le_R (approximation_growth_bounds.le_R_implies_le_E _ le_add_self)
  rw [approximation_growth_bounds.E_add_cancel]
  exact approximation_growth_bounds.approximate_function (b.mono le_self_add) (.mul (.pow (.pow (.le_of_le_R (approximation_growth_bounds.E_monotone _ le_self_add)) (u nR)) (u nR)) (.mul (.Le_antitone cS
    (.mul (.le_factorial (.pow m (.add (u g1) (u g1)))) (.pow (.mul .rational_num_bound m) (.mul (.add (.mul (u r1) (u r1)) .rational_num_bound) (.pow m (.add (u g1) (u g1)))))))
    (.pow (.pow m (u n_prime)) (u n_prime))))
theorem growth_function_property_covering_conjecture_and_divisibility_results (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (bounded_complex_number_property_holds_root_norm_and_integrality : fast_growing_bounds_algebraic.K.bounded_complex_number) (go : theta_series_lie_algebra.existence_of_cover 9) (cos : prop_group_element_decomposition) (F : ℕ → ℕ) (f : fast_growing_structure F) : factorial_divisibility_condition F :=
  fun n D μ₀ h₀ g r B 𝔲 e R s M hM dvd_map =>
  have b := s.2.2.1.1.1
  let ⟨h, i, T, c, t⟩ := main_divisibility_result_covering_conjecture_and_divisibility_results a x bounded_complex_number_property_holds_root_norm_and_integrality go cos n D μ₀ h₀ g r B 𝔲 e R s M hM ((Nat.factorial_dvd_factorial (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) f b le_rfl)).trans dvd_map)
  ⟨_, h, i, T, c.trans (iterate_bound_step_diophantine_approximation_bounds_8 (m := 0) f (le_add_right b) le_rfl), t⟩
end diophantine_approximation_bounds_7.covering_conjecture_and_divisibility_results
