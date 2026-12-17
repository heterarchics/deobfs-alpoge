module
public import Proofs.graded_nullstellensatz
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main

open MvPolynomial Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.bounded_integral_presentation hahn_series_homogeneous
open scoped Nat

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem property_monotone_in_b {σ μ κ : Type} [Fintype σ] [Fintype μ] [Fintype κ] {g g' : ℕ} (h : g ≤ g')
    {A : Matrix μ κ (MvPolynomial σ ℤ)} (hA : choice_admissibility g A) : choice_admissibility g' A :=
  ⟨hA.1.trans h, fun m i => poly_degree_monotone_algebraic_independence_bounding h (hA.2 m i)⟩

theorem small_factorization_with_grading.mono {c ι B : Type} [CommRing B] [Fintype c] [Fintype ι] {w : ι → B}
    {g g' a b : ℕ} {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    {D : Matrix (Fin a) (Fin b) (MvPolynomial c B)} (hD : small_factorization_with_grading w g ta tb D)
    (h : g ≤ g') : small_factorization_with_grading w g' ta tb D :=
  ⟨hD.exists_small.imp fun _ hA => ⟨property_monotone_in_b h hA.1, hA.2⟩, hD.homogeneous,
    fun k => ⟨(hD.matrix_column_membership k).1, (hD.matrix_column_membership k).2.trans (Int.ofNat_le.mpr h)⟩,
    fun l => ⟨(hD.tb_bounds l).1, (hD.tb_bounds l).2.trans (Int.ofNat_le.mpr h)⟩⟩

theorem degree_bound_sum_elim {E : alg_indep_data_algebraic_independence_bounding} {s : ℕ} {ι c : Type} [Fintype ι] [Fintype c] {w : ι → E.K}
    {y : c → E.K} (hy : E.good_tuple_structure_truncated_gauge_approximation s y) (hw : E.good_tuple_structure_truncated_gauge_approximation s w) : E.good_tuple_structure_truncated_gauge_approximation (s + s) (Sum.elim y w) := by
  refine ⟨hw.1.trans (Nat.le_add_right _ _), ?_, ?_⟩
  · rw [Fintype.card_sum]
    exact add_le_add hy.2.1 hw.2.1
  · rintro (l | l)
    exacts [(hy.2.2 l).imp fun _ h => ⟨h.1, poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_right _ _) h.2.1, h.2.2⟩,
      (hw.2.2 l).imp fun _ h => ⟨h.1, poly_degree_monotone_algebraic_independence_bounding (Nat.le_add_right _ _) h.2.1, h.2.2⟩]

section Away

variable {K ι : Type} [Field K] [CharZero K] {N : ℕ} (w : ι → K)

def eval_point_in_subring (N : ℕ) (i : ι) : ring_closure_with_inverse N w :=
  ⟨w i, Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

omit [CharZero K] in
theorem aeval_subring_coercion (N : ℕ) (P : MvPolynomial ι ℤ) :
    ((aeval (eval_point_in_subring w N) P : ring_closure_with_inverse N w) : K) = aeval w P :=
  DFunLike.congr_fun (comp_aeval (eval_point_in_subring w N) (ring_closure_with_inverse N w).subtype.toIntAlgHom) P

theorem divisor_is_unit_in_subring (hN : N ≠ 0) {n : ℕ} (hn : n ∣ N) :
    IsUnit (n : ring_closure_with_inverse N w) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast hn) (IsUnit.of_mul_eq_one
    ⟨(N : K)⁻¹, Subring.subset_closure (Set.mem_insert _ _)⟩ (Subtype.ext ?_))
  simp [hN]

theorem weight_satisfies_condition (hN : N ≠ 0) : is_integral_over_image N (eval_point_in_subring w N) := by
  have key : ∀ b ∈ ring_closure_with_inverse N w, ∃ (k : ℕ) (P : MvPolynomial ι ℤ), (N : K) ^ k * b = aeval w P := by
    intro b hb
    induction hb using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [⟨1, 1, by simp [hN]⟩, ⟨0, X i, by simp⟩]
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast, ← hP, ← hQ]
      ring
    | neg x _ hx =>
      obtain ⟨k, P, hP⟩ := hx
      exact ⟨k, -P, by rw [map_neg, ← hP, mul_neg]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, P, hP⟩ := hx
      obtain ⟨l, Q, hQ⟩ := hy
      refine ⟨k + l, P * Q, ?_⟩
      rw [map_mul, ← hP, ← hQ]
      ring
  intro b
  obtain ⟨k, P, hP⟩ := key b b.2
  exact ⟨k, P, Subtype.ext (by rw [aeval_subring_coercion, ← hP]; simp)⟩

end Away

theorem iterate_growth_bound_graded_kernel_cone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b g : ℕ} (h : g ≤ G^[i] b) :
    2 * g * (g + 1) ≤ G^[i + 2] b := by
  have h₁ : g + 1 ≤ G^[i + 1] b := by
    rw [Function.iterate_succ_apply']
    exact (hG.lower_tail_sup g).trans_le (hG.1 h)
  exact hG.dual_scalar_mul_le (two_mul g ▸ hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h h) h₁

theorem conjugacy_growth_transfer (existence_of_differentiable_determinant_function : kernel_matrix_factorization) (hrel : ideal_kernel_generation)
    (hcomp : graded_kernel_stability) (hgen : submodule_factorization_bound) (h_degree : matrix_chain_existence)
    {G G' : ℕ → ℕ} (h_level_relation_2 : level_relation 1 G G') (h_ideal_membership_3 : matrix_ideal_membership_lifting G) (hR : additive_pair_structure G) :
    effective_nullstellensatz_condition_graded_kernel_cone G' := by
  intro E s ι c _ _ _ w y N hw hy hN hdvd 𝔞 hhom hloc B' ν _ _ q m hm
  have hG := h_level_relation_2.1
  set x : ℕ → ℕ := fun j => G^[3 * j + 5] s with hx
  have hmono : ∀ {i j}, i ≤ j → x i ≤ x j := fun h => hG.lift_iterate_monotone (by omega) le_rfl
  have htop : G^[99] (x (Fintype.card c)) ≤ G' s :=
    (hG.iterate_bound_to_lift (x := x) (hy.2.1.trans (hG.le_iterate_self _ _))
      (hG.lift_iterate_monotone (i := 3 * 0 + 5) (by omega) le_rfl) fun j _ => by
        simp only [hx, ← Function.iterate_add_apply]
        exact hG.lift_iterate_monotone (by omega) le_rfl).trans (h_level_relation_2.2 s)
  have hunit : ∀ {n}, n ≤ G (x (Fintype.card c)) → IsUnit ((n ! : ℕ) : ring_closure_with_inverse N w) := fun h =>
    divisor_is_unit_in_subring w hN ((Nat.factorial_dvd_factorial
      (h.trans ((hG.lift_iterate_monotone (i := 1) (by omega) le_rfl).trans htop))).trans hdvd)
  have hle : ∀ {n i j}, n ≤ G^[i] s → i ≤ 5 → n ≤ x j := fun h hi => hG.up h (by omega)
  have h_nu_in_lattice := divisor_is_unit_in_subring w hN dvd_rfl
  have hB := weight_satisfies_condition w hN
  have hs₂ : G (s + s) ≤ G^[2] s := hG.apply_G_le_next_iterate (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (i := 0) le_rfl le_rfl)
  have hs₁ : G s ≤ G^[1] s := le_rfl
  obtain ⟨f, hf, degree_bound_5⟩ := hR E (s + s) _ _ (degree_bound_sum_elim hy hw)
  obtain ⟨h, hh, h_ideal_power⟩ := hR E s _ w hw
  have depth_dist_bound : 𝔞 = Ideal.span (Set.range fun j => eval_poly_ring_hom c (eval_point_in_subring w N) (f j)) :=
    hrel c ι _ _ E.K N (G (s + s))! (eval_point_in_subring w N) y f hB h_nu_in_lattice
      (hunit ((hle hs₂ (by omega)).trans (hG.lower_tail_sup _).le)) (fun j => (hf j).1) degree_bound_5
  obtain ⟨n, matrix_product_identity_implication, D, hD, h_gen_result⟩ := hgen c ι _ (eval_point_in_subring w N) (G^[3] s) 1 (G (s + s))
    (fun _ => 0) (Submodule.pi Set.univ fun _ => 𝔞) (Matrix.of fun _ j => f j) (by simp)
    (fun v boolean_component_weight d l _ => by
      unfold shifted_homogeneous_components
      split_ifs
      exacts [hhom _ (boolean_component_weight l trivial) _, zero_mem _])
    ⟨by
      have h₁ : s + s + 1 + G (s + s) ≤ G^[3] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hs₂.trans' (hG.lower_tail_sup (s + s))) hs₂
      have := hy.2.1
      have := hw.2.1
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega, fun _ j => poly_degree_monotone_algebraic_independence_bounding (hG.up hs₂ (by omega)) (hf j).2⟩
    fun v => by
      simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_one, depth_dist_bound,
        Ideal.mem_span_range_iff_exists_fun, _root_.funext_iff, mulVec, dotProduct,
        Matrix.map_apply, of_apply, mul_comm]
  obtain ⟨C, h₀, h₁, h_const_apply, hdiff, hex, hP⟩ := h_degree c (ring_closure_with_inverse N w) (Fintype.card c)
    (fun j _ _ ta tb D => small_factorization_with_grading (eval_point_in_subring w N) (x j) ta tb D)
    (fun _ _ _ _ _ _ h => h.homogeneous) (fun j hj a b ta tb D hD => by
      obtain ⟨A, hA, rfl⟩ := hD.exists_small
      obtain ⟨m, A', hA', hiff⟩ := existence_of_differentiable_determinant_function G h_ideal_membership_3 c ι _ _ N (G s)! (x j) a b (eval_point_in_subring w N) h A
        hB h_nu_in_lattice (hunit ((hle hs₁ (by omega)).trans (hG.lower_tail_sup _).le)) (hunit (hG.1 (hmono hj.le)))
        (by simpa using hle hs₁ (by omega))
        (fun i => ⟨Subtype.ext (by rw [aeval_subring_coercion]; exact (hh i).1),
          poly_degree_monotone_algebraic_independence_bounding (hle hs₁ (by omega)) (hh i).2⟩)
        (fun F hF => h_ideal_power F (by
          rw [RingHom.mem_ker, ← aeval_subring_coercion w N, hF, Subring.coe_zero])) hA
      obtain ⟨n, matrix_product_identity_implication, D', hD', h_matrix_product_2⟩ := hgen c ι _ (eval_point_in_subring w N) (G (x j)) b m tb
        (LinearMap.ker (A.map (eval_poly_ring_hom c (eval_point_in_subring w N))).mulVecLin) A'
        (fun l => ⟨(hD.tb_bounds l).1,
          (hD.tb_bounds l).2.trans (Int.ofNat_le.mpr (hG.lower_tail_sup _).le)⟩)
        (fun v boolean_component_weight d => hcomp c _ _ _ ta tb _ hD.homogeneous v boolean_component_weight d) hA' hiff
      exact ⟨n, matrix_product_identity_implication, D', hD'.mono (iterate_growth_bound_graded_kernel_cone hG (hG.apply_G_le_next_iterate le_rfl)), h_matrix_product_2⟩)
    1 n _ matrix_product_identity_implication D (hD.mono (iterate_growth_bound_graded_kernel_cone hG le_rfl))
  refine successor_is_witness _ c C 𝔞 (x (Fintype.card c)) 0 ⟨h₀, h_const_apply, fun v => ?_⟩
    (fun j hj => differential_surjectivity_implies_twist_bound (hex j (by omega)) 0)
    (fun j hj l => ((hP j hj).matrix_column_membership l).2.trans (Int.ofNat_le.mpr (hmono hj))) hloc B' ν q m
    ((hG.lower_tail_sup _).trans_le ((hG.lift_iterate_monotone (i := 1) (by omega) le_rfl).trans (htop.trans hm)))
  have hmul : ∀ (u : Fin n → _) k, (C.diff 0 *ᵥ (u ∘ Fin.cast h₁)) k = (D *ᵥ u) (Fin.cast h₀ k) :=
    fun u k => Fintype.sum_equiv (finCongr h₁) _ _ fun l => by simp [hdiff]
  constructor
  · rintro ⟨u, rfl⟩ k
    have := hmul (u ∘ Fin.cast h₁.symm) k
    exact this ▸ (h_gen_result _).mpr ⟨_, rfl⟩ _ trivial
  · intro boolean_component_weight
    obtain ⟨z, hz⟩ := (h_gen_result (v ∘ Fin.cast h₀.symm)).mp fun k _ => boolean_component_weight _
    exact ⟨z ∘ Fin.cast h₁, funext fun k => by rw [hmul, hz]; rfl⟩

end bounded_height_framework.gaussian_theta_transformations.equal_sums_powers_main
