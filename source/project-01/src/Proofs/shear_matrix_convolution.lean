module

public import Proofs.sieve_approximation_bounds_6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

theorem quadratic_bound_with_approximation {a b Z S β m : ℝ} (hS : 0 ≤ S) (map_c4_c6 : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 map_c4_c6)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left map_c4_c6 hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

def pair_index_to_nat (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem pair_index_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (pair_index_to_nat k v : K) := fun v w h => by
  simp only [pair_index_to_nat, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

theorem shear_matrix_onepoint_identity (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    matrix_map_int_to_ring K !![1, ((v : ℕ) : ℤ); 0, 1] = matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations (((pair_index_to_nat k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix_step_filtration_foundations.one_point_to_matrix_matrix_step_filtration_foundations, matrix_map_int_to_ring, pair_index_to_nat]

def mk_configured_data {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (hk : Function.Injective fun v => (pair_index_to_nat k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R) : matrix_step_filtration_foundations.matrix_step_function_data_structure M k where
  g v := matrix_map_int_to_ring K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [matrix_map_int_to_ring, Matrix.det_fin_two]
  reduced_matrix_construction v w h e := h (hk (by simpa [matrix_map_int_to_ring, pair_index_to_nat, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem fiber_non_norm {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k)
    (hg : ∀ v, D.g v = matrix_map_int_to_ring K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ} (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.exists_nonvanishing_homogeneous ((Q : K), ((1 : ℤ) : K)) :=
  ⟨fun e => by simpa using congrArg Prod.snd e, fun v => by simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_map_preserves_reduction, hg, matrix_map_int_to_ring] using hQ v⟩

variable {p : ℕ} [Fact p.Prime] [NeZero p] {witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j k : ℕ} {lam η α : ℝ} (S : dense_embedding_data witness_structure_algebraic_independence_closure n lam η)

theorem dist_le_of_map (hk : k ≤ p) (D : matrix_step_filtration_foundations.matrix_step_function_data_structure witness_structure_algebraic_independence_closure.M k) (hg : ∀ v, D.g v = matrix_map_int_to_ring _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.exists_nonvanishing_homogeneous (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.ef (Q, (1 : ℤ))) (S.map_2 (morphism_evaluation_at_points p (pair_index_to_nat k) x Q)) ≤ ∑ v, dist (D.z v) (S.map_2 (x v)) := by
  have hc := pair_index_injective (AlgebraicClosure (ZMod p)) p hk
  have e : D.ef (Q, (1 : ℤ)) = morphism_evaluation_at_points p (pair_index_to_nat k) D.z Q := by
    rw [eval_matches_divisor_function p hc witness_structure_algebraic_independence_closure.mass D (fun v => (hg v).trans (shear_matrix_onepoint_identity _ v)), ← D.step_identity_on_valid_points hQ, Int.cast_one]
  rw [e, dense_embedding_data.map_2, ← eval_commutes_with_homomorphism p hc]
  exact eval_lipschitz_in_z_probabilistic_independence_bounds p hc _ _ Q

def approximation_step_frobenius_approximation_convergence {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : bounded_computable_fn W n lam η) (j : ℕ) (α : ℝ) (E E' : product_finite_type → ZMod (p ^ n)) : W.M.F :=
  epsilon_bound_lo η lam • (T.galois_module_structure_galois_lattice_decomposition j α E ⊞₂ T.G j E')

theorem scalar_mul_preserves_dist_bound {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : product_finite_type → ℤ} (hX : Loc X) (hY : Loc Y)
    {z : witness_structure_algebraic_independence_closure.M.F} {δ : ℝ} (h : ∀ E E', zmod_equidistribution_main s E X → zmod_equidistribution_main s E' Y → dist z (S.map_2 (approximation_step_frobenius_approximation_convergence S.T j α E E')) ≤ δ) (g : equiv_relabeling_as_monodromy_matrix)
    {E E' : product_finite_type → ZMod (p ^ n)} (hE : zmod_equidistribution_main s E (loc_rename g X)) (h_k_exists_2 : zmod_equidistribution_main s E' (loc_rename g Y)) :
    dist (g • z) (S.map_2 (approximation_step_frobenius_approximation_convergence S.T j α E E')) ≤ δ := by
  refine le_of_eq_of_le ?_ (h _ _ (group_action_property_transfer hE hX) (group_action_property_transfer h_k_exists_2 hY))
  rw [← dist_smul g⁻¹, inv_smul_smul, ← S.map_preserves_group_action, approximation_step_frobenius_approximation_convergence, approximation_step_frobenius_approximation_convergence, smul_comm, smul_add_2, (T_satisfies S.T hj hα).eqv _ _ hE.1,
    (S.T.S_G_is j hj.le).eqv _ _ h_k_exists_2.1]

theorem weight_bound_convolution {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : bounded_computable_fn W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ eval_option_pl_u η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : proper_analytic_action_data E) (h_k_exists_2 : proper_analytic_action_data E') :
    hermitian_norm (approximation_step_frobenius_approximation_convergence T j α E E') ≤ 2 * lo η lam * √(n * eval_option_pl_u η) := by
  rw [approximation_step_frobenius_approximation_convergence, gauss_valuation_smul, epsilon_bound_lo, Real.coe_toNNReal _ hl]
  have := (norm_subadditive_sieve_projection_bounds _ _).trans (add_le_add (T_E_norm_bound T hj hα hw hE) (G_j_E_norm_bound T hj.le hw h_k_exists_2))
  nlinarith

theorem height_combinatorial_inequality {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (zero_set_exists : 0 ≤ Z) (morphism_evaluation_at_points : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have g_nonzero_tau : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : parameter_conditions η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem truncated_statement_sieve_approximation_bounds_2 {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : bounded_computable_fn W n lam η) :
    let x := fun v : Fin k => approximation_step_frobenius_approximation_convergence T j α (linear_form_shift E₁ E₂ (pair_index_to_nat k v)) E₂
    (∀ v, (k * hermitian_norm (x v)) ^ 2 - hermitian_norm (morphism_evaluation_at_points p (pair_index_to_nat k) x Q) ^ 2 ≤ 2 * k * lo η lam * (hi_embedding η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • morphism_evaluation_at_points p (pair_index_to_nat k) x Q)
      (T.galois_module_structure_galois_lattice_decomposition j (α - 1 / k) (linear_form_shift E₁ E₂ Q) ⊞₂ T.galois_module_structure_galois_lattice_decomposition j (1 / k) E₂) ≤ η * √(2 * eval_option_pl_u η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.truncated_statement_alpha_bound j hj k (pair_index_to_nat k) Q α E₁ E₂ (by omega) (pair_index_injective _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.exp_bound_from_log_inequality, hw.small]

include hl
theorem inverse_scaling_dist_bound {h : witness_structure_algebraic_independence_closure.M.F} {e : ℝ}
    (hh : dist h (S.map_2 (morphism_evaluation_at_points p (pair_index_to_nat k) (fun v => approximation_step_frobenius_approximation_convergence S.T j α (linear_form_shift E₁ E₂ (pair_index_to_nat k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * epsilon_bound_lo η lam)⁻¹ • h) (S.map_2 (S.T.galois_module_structure_galois_lattice_decomposition j (α - 1 / k) (linear_form_shift E₁ E₂ Q) ⊞₂ S.T.galois_module_structure_galois_lattice_decomposition j (1 / k) E₂)) ≤
      e + 2 * η * √(eval_option_pl_u η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.lower_endpoint_bound]
  have h₁ := (truncated_statement_sieve_approximation_bounds_2 hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.map_preserves_distance_core_morphism_isometry_2, S.map_preserves_nnneg_smul] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, epsilon_bound_lo, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * eval_option_pl_u η) ≤ 2 * √(eval_option_pl_u η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * eval_option_pl_u η) / k ≤ η * (2 * √(eval_option_pl_u η)) / k := by gcongr
      _ = _ := by ring

theorem quadratic_form_bound_sieve_approximation_bounds_2 {W : alg_closure_zmod_p_probabilistic_independence_bounds p} (T : bounded_computable_fn W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(eval_option_pl_u η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - hermitian_norm (approximation_step_frobenius_approximation_convergence T j α (linear_form_shift E₁ E₂ (pair_index_to_nat k v)) E₂)| ≤ β)
    (hb : |b - hermitian_norm (morphism_evaluation_at_points p (pair_index_to_nat k) (fun v => approximation_step_frobenius_approximation_convergence T j α (linear_form_shift E₁ E₂ (pair_index_to_nat k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * eval_option_pl_u η) := by
  set x := fun v : Fin k => approximation_step_frobenius_approximation_convergence T j α (linear_form_shift E₁ E₂ (pair_index_to_nat k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.lower_endpoint_bound]
  have hw0 : 0 ≤ eval_option_pl_u η := by linarith [hw.h_eta_bound_7, hw.pos]
  have zero_set_exists : 0 ≤ ∑ v, hermitian_norm (x v) := Finset.sum_nonneg fun v _ => sup_det_nonneg _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => hermitian_norm (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have morphism_evaluation_at_points : ∑ v, hermitian_norm (x v) ≤ k * hermitian_norm (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (truncated_statement_sieve_approximation_bounds_2 hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, hermitian_norm (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (quadratic_bound_with_approximation (m := k * lo η lam * ((1 + η) * lo η lam * √(eval_option_pl_u η) ^ 2)) (sup_det_nonneg _)
    (eval_weight_bound_by_sum p (pair_index_injective _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ zero_set_exists morphism_evaluation_at_points 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := height_combinatorial_inequality (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (eval_option_pl_u η)) hη ((abs_nonneg _).trans hb) hβ zero_set_exists (morphism_evaluation_at_points.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact weight_bound_convolution T hj ⟨by linarith, hα'⟩ hw0 hlo (combined_seq_pair_property hE _) (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
