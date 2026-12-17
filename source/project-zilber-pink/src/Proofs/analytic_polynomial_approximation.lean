import Proofs.analytic_lie_extension

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_polynomial_separation
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {σ : Type} {a b : ℕ} {F F' : (σ → ℂ) → ℂ}
def hermitian_complex_structure (a : ℕ) (F : (σ → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial σ ℂ, P.totalDegree ≤ a ∧ ∀ x, eval x P = F x
theorem hermitian_complex_structure.const (c : ℂ) : hermitian_complex_structure a fun _ : σ → ℂ => c := ⟨C c, by simp, fun _ => eval_C _⟩
theorem hermitian_complex_structure.projection_2 (i : σ) : hermitian_complex_structure 1 fun x => x i := ⟨X i, (totalDegree_X _).le, fun _ => eval_X _⟩
theorem hermitian_complex_structure.mono (h : hermitian_complex_structure a F) (e : a ≤ b) : hermitian_complex_structure b F := h.imp fun _ c => ⟨c.1.trans e, c.2⟩
theorem hermitian_complex_structure.mul (h : hermitian_complex_structure a F) (h' : hermitian_complex_structure b F') : hermitian_complex_structure (a + b) fun x => F x * F' x :=
  let ⟨P, p, e⟩ := h
  let ⟨Q, q, e'⟩ := h'
  ⟨P * Q, (totalDegree_mul _ _).trans (Nat.add_le_add p q), fun x => by rw [map_mul, e, e']⟩
theorem hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] {H : ι → (σ → ℂ) → ℂ} (h : ∀ i, hermitian_complex_structure a (H i)) : hermitian_complex_structure a fun x => ∑ i, H i x := by
  choose P p e using h
  exact ⟨∑ i, P i, totalDegree_finsetSum_le fun i _ => p i, fun x => by simp only [map_sum, e]⟩
theorem hermitian_complex_structure.height_prod_le {m : ℕ} {H : Fin m → (σ → ℂ) → ℂ} (h : ∀ i, hermitian_complex_structure a (H i)) : hermitian_complex_structure (m * a) fun x => ∏ i, H i x := by
  choose P p e using h
  exact ⟨∏ i, P i, (totalDegree_finset_prod _ _).trans ((Finset.sum_le_sum fun i _ => p i).trans (by simp)),
    fun x => by simp only [map_prod, e]⟩
theorem hermitian_complex_structure.dual_rep {m n : Type} [Fintype m] [Fintype n] {A : (σ → ℂ) → Matrix m n ℂ} (h : ∀ i j, hermitian_complex_structure a fun x => A x i j)
    (φ : Matrix m n ℂ →ₗ[ℂ] ℂ) : hermitian_complex_structure a fun x => φ (A x) := by
  classical
  have := hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 fun i => hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 fun j => (h i j).mul (hermitian_complex_structure.const (a := 0) (φ (single i j 1)))
  convert this using 2 with x
  conv_lhs => rw [matrix_eq_sum_single (A x)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem rank_bound_polynomial_characterization {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : (σ → ℂ) → V → W) (hf : ∀ x, IsLinearMap ℂ (f x)) (h : ∀ A (φ : W →ₗ[ℂ] ℂ), hermitian_complex_structure a fun x => φ (f x A))
    (U : Submodule ℂ V) (μ : ℕ) : ∃ 𝒬 : Set (MvPolynomial σ ℂ), (∀ P ∈ 𝒬, P.totalDegree ≤ (μ + 1) * a) ∧
      ∀ x, (∀ P ∈ 𝒬, eval x P = 0) ↔ Module.finrank ℂ (Submodule.span ℂ (f x '' U)) ≤ μ := by
  have : ∀ p : (Fin (μ + 1) → U) × (W →ₗ[ℂ] Fin (μ + 1) → ℂ),
      hermitian_complex_structure ((μ + 1) * a) fun x => (Matrix.of fun i => p.2 (f x (p.1 i))).det := fun p => by
    simp only [det_apply']
    exact hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 fun s => ((hermitian_complex_structure.const (a := 0) _).mul (hermitian_complex_structure.height_prod_le fun i => h _ (LinearMap.proj i ∘ₗ p.2))).mono (by omega)
  choose P p e using this
  refine ⟨Set.range P, Set.forall_mem_range.2 p, fun x => ?_⟩
  simp only [Set.forall_mem_range, e]
  refine ⟨fun z => by_contra fun c => ?_, fun c p => by_contra fun n => ?_⟩
  · obtain ⟨v, boolean_component_weight⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt (not_le.1 c))
    choose A a1 a2 using fun k => (Submodule.span_eq (U.map ((hf x).mk' _))).le (v k).2
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℂ fun k => (v k : W)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (boolean_component_weight.map' _ (Submodule.ker_subtype _)).fintypeLinearCombination_injective)
    have := z (fun k => ⟨A k, a1 k⟩, L)
    rw [show (Matrix.of fun i => L (f x (A i))) = 1 from Matrix.ext fun i j => by
      have : L (v i) = Pi.single i 1 := by simpa using LinearMap.congr_fun hL (Pi.single i 1)
      rw [of_apply, show f x (A i) = v i from a2 i, this, one_apply, Pi.single_apply]
      simp only [eq_comm], det_one] at this
    exact one_ne_zero this
  · have := (LinearIndependent.of_comp (v := fun k => (⟨f x (p.1 k), Submodule.subset_span ⟨_, (p.1 k).2, rfl⟩⟩ :
      Submodule.span ℂ (f x '' U))) (p.2 ∘ₗ Submodule.subtype _)
      (linearIndependent_rows_of_det_ne_zero n)).fintype_card_le_finrank.trans c
    simp at this
end

def bezout_coprime_data (ι : Type) (δ : ℕ) (U : Submodule ℂ (matrix_over (g + r) ℂ)) : Prop := ∃ 𝒬 : Set (MvPolynomial (ι ⊕ grid_pair (g + r)) ℂ),
  (∀ P ∈ 𝒬, P.totalDegree ≤ δ) ∧ ∀ d, ∀ T ∈ extended_siegel_domain g r, (∀ P ∈ 𝒬, eval (Sum.elim d (eval_grid_pair T)) P = 0) ↔ to_onnf_abbrev T ∈ U

theorem lie_algebra_submodule_polynomial_bound (l : symplectic_orbit_axioms_bundle) (ι : Type) {𝔥 : Lie (g + r)} {y : triplet_structure (g + r)} (a : good_sequence_properties 𝔥 y) :
    bezout_coprime_data ι ((4 * ((g + r) * (g + r)) + 1) * 2) (cons_bit 𝔥) := by
  let p : (ι ⊕ grid_pair (g + r) → ℂ) → triplet_structure (g + r) := fun x => Matrix.of fun i j => x (.inr (i, j))
  have h_one_mem_l : ∀ i j, hermitian_complex_structure 1 fun x => tau_matrix (p x) i j := by
    rintro i (j | j)
    · exact hermitian_complex_structure.const ((1 : triplet_structure (g + r)) i j)
    · simpa [tau_matrix, p] using (hermitian_complex_structure.const (a := 0) (-1)).mul (hermitian_complex_structure.projection_2 (Sum.inr (i, j) : ι ⊕ grid_pair (g + r)))
  have hr1_extra_arg : ∀ i j, hermitian_complex_structure 1 fun x => extract_row_from_torus (p x) i j := by
    rintro (i | i) j
    · exact hermitian_complex_structure.projection_2 (Sum.inr (i, j) : ι ⊕ grid_pair (g + r))
    · exact hermitian_complex_structure.const ((1 : triplet_structure (g + r)) i j)
  have m1 : ∀ (A : matrix_over (g + r) ℂ) i j, hermitian_complex_structure 1 fun x => (tau_matrix (p x) * A) i j := fun A i j =>
    hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 fun k => (h_one_mem_l i k).mul (hermitian_complex_structure.const (a := 0) _)
  have double_poly_map : ∀ (A : matrix_over (g + r) ℂ) i j, hermitian_complex_structure 1 fun x => (A * extract_row_from_torus (p x)) i j := fun A i j =>
    hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 fun k => (hermitian_complex_structure.const (a := 0) _).mul (hr1_extra_arg k j)
  obtain ⟨𝒬, q_bracket_bound, pm_identity⟩ := rank_bound_polynomial_characterization (a := 2) (fun x (A : matrix_over (g + r) ℂ) => tau_matrix (p x) * A * extract_row_from_torus (p x))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩)
    (fun A => hermitian_complex_structure.dual_rep fun i j => hermitian_complex_structure.height_sum_le_bounded_arithmetic_instances_3 fun k => (m1 A i k).mul (hr1_extra_arg k j)) (cons_bit 𝔥) (module_finite_bound (cons_bit 𝔥) y)
  obtain ⟨h_finset_member, ev_negation_identity, four_arg_typed_product⟩ := rank_bound_polynomial_characterization (a := 1) (fun x (A : matrix_over (g + r) ℂ) => (tau_matrix (p x) * A, A * extract_row_from_torus (p x)))
    (fun _ => ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩) (fun A φ => by
      obtain ⟨P, bound_iterated, k_leq_R_bound⟩ := hermitian_complex_structure.dual_rep (m1 A) (φ ∘ₗ LinearMap.inl _ _ _)
      obtain ⟨Q, card_le_two_pow_T, block_matrix_assembly⟩ := hermitian_complex_structure.dual_rep (double_poly_map A) (φ ∘ₗ LinearMap.inr _ _ _)
      exact ⟨P + Q, (totalDegree_add _ _).trans (max_le bound_iterated card_le_two_pow_T), fun x => by
        rw [map_add, k_leq_R_bound, block_matrix_assembly]; simp [← map_add]⟩) (cons_bit 𝔥) (bilinear_rank (cons_bit 𝔥) y)
  have height_zero_real : module_finite_bound (cons_bit 𝔥) y ≤ (g + r) * (g + r) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : bilinear_rank (cons_bit 𝔥) y ≤ 4 * ((g + r) * (g + r)) :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  refine ⟨𝒬 ∪ h_finset_member, fun P h => h.elim (fun h => (q_bracket_bound P h).trans (by omega)) fun h => (ev_negation_identity P h).trans (by omega), fun d T hT => ?_⟩
  simp only [Set.mem_union, or_imp, forall_and, pm_identity, four_arg_typed_product]
  exact (((l.main_boundedness g r).1 𝔥 y a).1 T hT).symm.trans ⟨fun h => h.2.2, fun h => ⟨hT, a.2.1, h⟩⟩

theorem analytic_locally_countable_constant {n : ℕ} {T : ℂ → triplet_structure n} (h : smooth_decay_condition (matrix_eq_entrywise T)) {𝒞 : Set (triplet_structure n)} (c : 𝒞.Countable) (h1 : ∀ᶠ t in 𝓝 0, T t ∈ 𝒞) :
    ∀ t ∈ ball (0 : ℂ) 1, T t = T 0 := fun t ht => Matrix.ext fun i j => by
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (ball_mem_nhds 0 one_pos))
  refine (N.analytic_on_nhd_composition h (i, j)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => T 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (Metric.eventually_nhds_iff_ball.2 ⟨ε, e0, fun u hu => ?_⟩) ht
  exact (c.image fun A => A i j).isTotallyDisconnected _ (Set.image_subset_iff.2 fun t ht => ⟨_, (he t ht).1, rfl⟩)
    ((convex_ball _ _).isPreconnected.image _ ((h (i, j)).continuousOn.mono fun t ht => (he t ht).2))
    ⟨u, hu, rfl⟩ ⟨0, mem_ball_self e0, rfl⟩

end theta_series_lie_algebra.lie_algebra_polynomial_separation
