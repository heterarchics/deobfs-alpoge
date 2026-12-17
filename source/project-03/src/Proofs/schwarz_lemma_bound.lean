module
public import Proofs.multi_level_vanishing_bounds
public import Proofs.frame_vanishing_bounds
public import Proofs.knapsack_solution
public import Proofs.integer_nullspace_bounded
public import Proofs.gaussian_theta_transformations_10
public import Proofs.gamma_root_of_unity_action

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem upper_triangle_cardinality_formula (g : ℕ) : Fintype.card (upper_triangle_indices g) = triangular_number_frame_existence_vanishing_bounds g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, triangular_number_frame_existence_vanishing_bounds]

private theorem valuation_pow_gaussian_theta_transformations {d : ℕ} {F : mv_polynomial_over_mv g} (hF : is_polynomial_of_degree d F) (e : ℕ) :
    is_polynomial_of_degree (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using degree_algebraMap_eq_zero (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem product_preserves_bound {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → mv_polynomial_over_mv g)
    (hF : ∀ i ∈ s, is_polynomial_of_degree (d i) (F i)) : is_polynomial_of_degree (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degree_algebraMap_eq_zero (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem product_bound_with_weights (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → mv_polynomial_over_mv g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (h_admissible_representability : ∀ i, bounded_coefficient_representation_frame_existence_vanishing_bounds M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M W (2 ^ (triangular_number_frame_existence_vanishing_bounds g * Fintype.card ι) * (2 ^ triangular_number_frame_existence_vanishing_bounds g * H) ^ W)
      ((E + triangular_number_frame_existence_vanishing_bounds g) * W + triangular_number_frame_existence_vanishing_bounds g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := bound_predicate_finset_prod hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (upper_triangle_indices g) * H) ^ e i) (fun i => (E + Fintype.card (upper_triangle_indices g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (h_admissible_representability i).pow hM (e i)
  rw [hwe, upper_triangle_cardinality_formula] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem ne_zero_instance (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (data_tuple_type g M) = factorial_power_bound_frame_existence_vanishing_bounds_2 g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [data_tuple_type, derivation_rank_kernel_structure, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, factorial_power_bound_frame_existence_vanishing_bounds_2]
  ring_nf

theorem schwarz_lemma_main_frame_existence_vanishing_bounds (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → mv_polynomial_over_mv g)
    (Y : data_tuple_type g M → ι → mv_polynomial_over_mv g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : triangular_number_frame_existence_vanishing_bounds g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree (w i) (X i))
    (hY : ∀ (Γ : automorphism_data_structure g M) (i : ι), Γ.comap_alg_hom (Y Γ.gamma_to_reduced_data i) = X i)
    (h_admissible_representability : ∀ κ i, bounded_coefficient_representation_frame_existence_vanishing_bounds M (w i) H E (Y κ i)) (h_homogeneous_in_set : vanishing_implies_zero_frame_existence_vanishing_bounds g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ exponent_count_frame_existence_vanishing_bounds g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ aux_product_bound g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = exponential_base g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = exponent_count_frame_existence_vanishing_bounds g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = tower_bound_frame_existence_vanishing_bounds g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (factorial_power_bound_frame_existence_vanishing_bounds_2 g M * (8 * M ^ 2)) * (3 * C * k * r) ^ triangular_number_frame_existence_vanishing_bounds g := by
    rw [hS, exponential_base]
    ring
  have v_le_bound_expr : 0 < factorial_power_bound_frame_existence_vanishing_bounds_2 g M := by
    unfold factorial_power_bound_frame_existence_vanishing_bounds_2
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have h_u_pos : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (triangular_number_frame_existence_vanishing_bounds g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul v_le_bound_expr this]
  have h_tau_3 : W = r * k * (S - 1) := by rw [hW, hS, exponent_count_frame_existence_vanishing_bounds]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [h_tau_3, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := knapsack_solution w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => knapsack_weighted_sum_equals_W hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => knapsack_weighted_sum_leq_W (fun i => (hw i).1) hi₀ hsum a
  have h_nat_degree_bound_3 : ∀ κ a, bounded_coefficient_representation_frame_existence_vanishing_bounds M W (2 ^ (triangular_number_frame_existence_vanishing_bounds g * r) * (2 ^ triangular_number_frame_existence_vanishing_bounds g * H) ^ W)
      ((E + triangular_number_frame_existence_vanishing_bounds g) * W + triangular_number_frame_existence_vanishing_bounds g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact product_bound_with_weights hM (Y κ) w (fun i => e a i) hH (h_admissible_representability κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (h_nat_degree_bound_3 κ a).2.2 m
  let dec : (upper_triangle_indices g → Fin (2 * T + 1)) → upper_triangle_indices g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (data_tuple_type g M × (upper_triangle_indices g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if diagonal_sum_gaussian_theta_transformations_3 (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have h_mat : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with pred_trace
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have alternative_bound_from_bundle_holds : (diagonal_sum_gaussian_theta_transformations_3 (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, tower_bound_frame_existence_vanishing_bounds, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left alternative_bound_from_bundle_holds _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel h_u_pos]
  have hrows : 2 * Fintype.card (data_tuple_type g M × (upper_triangle_indices g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (data_tuple_type g M), ne_zero_instance hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, upper_triangle_cardinality_formula, hT, h_tau_3, hS']
    have h := exponential_inequality_frame_existence_vanishing_bounds (triangular_number_frame_existence_vanishing_bounds g) r k C (factorial_power_bound_frame_existence_vanishing_bounds_2 g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (factorial_power_bound_frame_existence_vanishing_bounds_2 g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (factorial_power_bound_frame_existence_vanishing_bounds_2 g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ triangular_number_frame_existence_vanishing_bounds g - 1) + 1)) + 1) ^ triangular_number_frame_existence_vanishing_bounds g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := bounded_height_framework.ring_localization_derivation.integer_nullspace_bounded Mat A h_mat hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have e_injective : Function.Injective e := knapsack_solution_injective w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, e_injective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have h_aeval_zero_12 : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => e_injective h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = aux_product_bound g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, aux_product_bound, ← hS, ← hA, mul_assoc]
  ·
    have h_pair_in_s_2 : ∀ a, ∏ i, X i ^ e a i ∈ generated_subalgebra_closure g M ∧ is_polynomial_of_degree W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := product_preserves_bound Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => valuation_pow_gaussian_theta_transformations (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [h_aeval_zero_12]
    refine h_homogeneous_in_set W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (h_pair_in_s_2 a)))
      fun Γ G _ hG m hm => ?_
    have pullback_pos_def_instance : Γ.comap_alg_hom (∑ a, (c a : ℂ) • ∏ i, Y Γ.gamma_to_reduced_data i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.action_injective (hG.trans pullback_pos_def_instance.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : subadditivity_condition_gaussian_theta_transformations m
    · have h_applied_8 : diagonal_sum_gaussian_theta_transformations_3 m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have height_product_bound_height_invariance_and_dependence : ∀ p, |m p| ≤ (T : ℤ) := bounded_coefficients_pointwise hadm h_applied_8
      let i : upper_triangle_indices g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (height_product_bound_height_invariance_and_dependence p); omega⟩
      have h_frobenius_defect_eq : dec i = m := funext fun p => by
        have := abs_le.1 (height_product_bound_height_invariance_and_dependence p)
        simp only [dec, i]
        omega
      have height_bound_bilinear : ∀ j, ∑ a, wt Γ.gamma_to_reduced_data a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.gamma_to_reduced_data, i, j)
        simp only [mulVec, dotProduct, Mat, h_frobenius_defect_eq, h_applied_8, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.gamma_to_reduced_data a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * root_of_unity_exponential M ^ (j : ℕ)) (height_bound_bilinear j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(h_nat_degree_bound_3 Γ.gamma_to_reduced_data a).1.fourier_coefficient_vanishes_for_non_admissible hM W hadm, mul_zero]

end bounded_height_framework.gaussian_theta_transformations.additive_pair_structure
