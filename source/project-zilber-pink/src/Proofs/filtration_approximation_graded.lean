import Proofs.rho_invariant_filtration

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.N.A
open Module Submodule Filter Topology

theorem lead {A : Type} {𝓕 : Filter A} {r : ℕ} {τ γ : A → Fin r → ℝ} {γ₀ : Fin r → ℝ} {k : Fin r}
    (h1 : Tendsto (τ · k) 𝓕 atTop) (h2 : ∀ i, k < i → Tendsto (fun p => τ p k - τ p i) 𝓕 atTop)
    (h3 : ∀ i, Tendsto (γ · i) 𝓕 (𝓝 (γ₀ i))) (h4 : ∀ i < k, ∀ᶠ p in 𝓕, γ p i = 0) (h5 : 0 < γ₀ k) :
    Tendsto (fun p => ∑ i, (Real.exp (τ p i) - 1) * γ p i) 𝓕 atTop := by
  have e := Real.tendsto_exp_neg_atTop_nhds_zero
  have := tendsto_finset_sum (x := 𝓕) (f := fun i p => (Real.exp (-(τ p k - τ p i)) - Real.exp (-τ p k)) * γ p i)
    (a := fun i => if i = k then γ₀ k else 0) Finset.univ fun i _ => by
      rcases lt_trichotomy i k with h | rfl | h
      · rw [if_neg h.ne]
        exact tendsto_const_nhds.congr' ((h4 i h).mono fun p q => by simp [q])
      · simpa using ((e.comp h1).const_sub 1).mul (h3 i)
      · simpa [h.ne'] using ((e.comp (h2 i h)).sub (e.comp h1)).mul (h3 i)
  refine ((Real.tendsto_exp_atTop.comp h1).atTop_mul_pos (by simpa using h5) this).congr fun p => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, ← mul_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add]
  simp

variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
namespace structure_ambient_group_axioms
variable (M : structure_ambient_group_axioms κ θ ex X p T)
include M

theorem shift (F : filtration_structure_filtration_weight_decomposition W) (D : Dual κ W) {s : Finset ℤ} (s0 : 0 ∈ s) {ψ : ℤ → ℝ} (p0 : ψ 0 = 0)
    (add : ∀ b ∈ s, ∀ c ∈ s, b + c ∈ s → ψ (b + c) = ψ b + ψ c) (hy : y ∈ X)
    (hs : ∀ b, ∀ x ∈ to_onnf_abbrev W (θ y) b, x ≠ 0 → b ∈ s) : ∃ x ∈ X, (∃ v : ℤ → G, x = ∑ b ∈ s, Real.exp (-ψ b) • v b ∧
      ∀ b, v b ∈ to_onnf_abbrev W (θ y) b ∧ quasi_parallelogram_law κ (θ y) (v b) (v b) ≤ quasi_parallelogram_law κ (θ y) y y) ∧
    (∀ q : G →ₗ[ℝ] G, (∀ x, q (θ y x) = θ y (q x)) → (∀ b, ∀ x ∈ W b, q x ∈ W b) → q y ∈ W 0 → q x = q y) ∧
    ∃ g : G →ₗ[ℝ] G, y = g x ∧ ∀ b, ∀ v ∈ to_onnf_abbrev W (θ x) b, g v = Real.exp (ψ b) • v := by
  have P := M.theorem_combining_ld_tb y hy
  obtain ⟨H, -, h⟩ := shift_deriv P.tocartan_involution_structure F D (R := s) hs ψ add fun b m n => by
    have := add b m _ n (by simpa using s0)
    rw [add_neg_cancel, p0] at this
    linarith
  obtain ⟨π, h1, h2, h3, h4⟩ := exists_graded_projections P.tocartan_involution_structure F D hs
  have e : ∀ b, ∀ x ∈ to_onnf_abbrev W (θ y) b, ex (-H) x = Real.exp (-ψ b) • x := fun b x m =>
    M.span_covers_top _ _ _ (by rw [neg_lie, h b x m, neg_smul])
  have e1 : ex (-H) y = ∑ b ∈ s, Real.exp (-ψ b) • π b y :=
    (congrArg _ (h2 y).symm).trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => e b _ (h3 b y).1))
  refine ⟨_, M.mem (-H) y hy, ⟨_, e1, fun b => h3 b y⟩, fun q a1 a2 a3 => ?_, ex H, (M.inv _ _).symm, fun b v m => ?_⟩
  · have k := h4 q fun b x m => ⟨a2 _ _ m.1, mem_comap.2 (a1 x ▸ a2 _ _ m.2)⟩
    have kappa_injective : q y ∈ to_onnf_abbrev W (θ y) 0 := ⟨a3, mem_comap.2 (by rwa [← a1, P.fix])⟩
    simp [e1, k, h1 _ 0 _ kappa_injective, s0, p0]
  · have k := M.analytic_extension_composition (weight_decomposition_membership_filtration_weight_decomposition P.tocartan_involution_structure F D h) m
    have matrix_right_inverse := M.inv (-H) v
    rw [M.inv] at k
    rw [neg_neg, e b _ k] at matrix_right_inverse
    nth_rw 2 [← matrix_right_inverse]
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem param_matrix {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : triangular_group_structure ρ φ₁) (F : filtration_structure_filtration_weight_decomposition W) (D : Dual κ W) (h : ∀ b, auxiliary_structure_analytic_functions_and_graded_rings ρ (W b))
    (hy : y ∈ X) : ∃ (r : ℕ) (e : Fin r → G) (b : Fin r → ℤ), p y r e ∧ Or (θ y) y e ∧ period_domain_seminorm_axiom_bundle e (θ y ∘ e) ∧ StrictAnti b ∧
      (∀ i, 0 < b i ∧ e i ≠ 0 ∧ e i ∈ to_onnf_abbrev W (θ y) (b i)) ∧ y - ∑ i, (e i + θ y (e i)) ∈ to_onnf_abbrev W (θ y) 0 ∧
      ∀ t : Finset (Fin r), (∀ i ∈ t, ∀ j ∉ t, i < j) →
        (∀ z ∈ W 0, ad_invariant_submodule_filtration_weight_decomposition z (ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ y ∘ e) t) 2)) ∧ auxiliary_structure_analytic_functions_and_graded_rings ρ (ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ y ∘ e) t) 2) := by
  have P := M.theorem_combining_ld_tb y hy
  obtain ⟨H, a1, a2, -⟩ := exists_lie_algebra_embedding P.tocartan_involution_structure F D
  obtain ⟨r, e, l, analytic, p_adic_prime_nonzero, perm_cond_apply, O, rfl⟩ := P.spec H a1
  have E := O.apply_group_element_at_index P.tocartan_involution_structure (M.wt y hy r e perm_cond_apply)
  choose b hb _ using fun i => F.degree_2 a2 (p_adic_prime_nonzero i).2 (O.orthogonal_bracket_yields_scalar l i)
  refine ⟨r, e, b, perm_cond_apply, O, E, fun i j k => ?_, fun i => ⟨?_, (p_adic_prime_nonzero i).2, eigenvector_in_graded_component P.tocartan_involution_structure F a2 a1 (hb i ▸ O.orthogonal_bracket_yields_scalar l i)⟩,
    eigenvector_in_graded_component P.tocartan_involution_structure F a2 a1 ?_, fun t => R.invariant_subspace_under_lie_action F h E (fun i => (p_adic_prime_nonzero i).1) analytic a2⟩
  · exact Int.cast_lt (R := ℝ).1 (by linarith [analytic k, hb i, hb j])
  · exact Int.cast_pos (R := ℝ).1 (by linarith [(p_adic_prime_nonzero i).1, hb i])
  · rw [period_domain_seminorm_axiom_bundle.bracket_linear_combination_eigenvalue_coroot_bracket_relations (m := 0) (by simpa [-lie_sub] using O.h_nonzero P)]
    simp

variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, ad_invariant_submodule_filtration_weight_decomposition u S) (top_divides_y0 : ad_invariant_submodule_filtration_weight_decomposition z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * quasi_parallelogram_law κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ quasi_parallelogram_law κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → quasi_parallelogram_law κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → quasi_parallelogram_law κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub top_divides_y0 red

theorem sq_implies : ∃ (a : Option ι → ℤ) (ψ : G → ℤ → ℝ) (x : G → G), ∃ x₀ ∈ X, filtration_structure_filtration_weight_decomposition (analytic_continuation_data bs a) ∧ Dual κ (analytic_continuation_data bs a) ∧
    Tendsto x 𝒰 (𝓝[X] x₀) ∧ a none = 0 ∧
    (∀ y, ψ y 0 = 0 ∧ ∀ b ∈ Set.range a, ∀ c ∈ Set.range a, b + c ∈ Set.range a → ψ y (b + c) = ψ y b + ψ y c) ∧
    (∀ b ∈ Set.range a, ∀ c ∈ Set.range a, c < b → Tendsto (fun y => ψ y b - ψ y c) (𝒰 : Filter G) atTop) ∧
    (∀ᶠ y in (𝒰 : Filter G), x y - z ∈ S ∧ ∃ g : G →ₗ[ℝ] G, y = g (x y) ∧
      ∀ b, ∀ v ∈ to_onnf_abbrev (analytic_continuation_data bs a) (θ (x y)) b, g v = Real.exp (ψ y b) • v) ∧
    ∀ y ∈ X, y - z ∈ S → ∀ (r : ℕ) (b : Fin r → ℤ) (v : Fin r → G), StrictAnti b →
      (∀ i, 0 < b i ∧ v i ∈ to_onnf_abbrev (analytic_continuation_data bs a) (θ y) (b i)) → y - ∑ i, (v i + θ y (v i)) ∈ to_onnf_abbrev (analytic_continuation_data bs a) (θ y) 0 → ∀ i, v i ∈ S := by
  classical
  obtain ⟨a, ψ, C, C0, a0, lo, val, add, tail_span⟩ := ultrafilter_character_bound 𝒰 χ h0 (red.mono fun y h => h.2.2.1.1)
  obtain ⟨F, D, f1, f2⟩ := galois_equiv_iff (bs := bs) c0 h0 a0 val (red.mono fun y h => ⟨(M.theorem_combining_ld_tb y h.1).tocartan_involution_structure, h.2.2.1⟩)
  have h_theta_closed : ∀ y, y - z ∈ S → ∀ x ∈ S, θ y x ∈ S := fun y h x m => by
    have : ad_invariant_submodule_filtration_weight_decomposition y S := fun x m => by simpa using add_mem (sub _ h x m) (top_divides_y0 x m)
    exact M.coefficient_true_branch y x ▸ add_mem m (smul_mem _ _ (this _ (this x m)))
  obtain ⟨y₁, m1, double_poly_map, -⟩ := red.exists
  obtain ⟨q, q0, q_bracket_bound⟩ := rel (M.theorem_combining_ld_tb y₁ m1).tocartan_involution_structure (h_theta_closed y₁ double_poly_map)
  replace q_bracket_bound := fun y (h : y ∈ X) k => q_bracket_bound _ (M.theorem_combining_ld_tb y h).tocartan_involution_structure (h_theta_closed y k)
  have zeta_first_n_coords : ∀ y, y - z ∈ S ↔ q y = q z := fun y => by rw [← q0, map_sub, sub_eq_zero]
  have pm_identity := f1 q (red.mono fun y h x => (q_bracket_bound y h.1 h.2.1 x).2)
  have ev_negation_identity := f2 (q z) (red.mono fun y h => by rw [← (zeta_first_n_coords y).1 h.2.1, ← (q_bracket_bound y h.1 h.2.1 y).1, (M.theorem_combining_ld_tb y h.1).fix])
  have nu : ∀ y ∈ X, quasi_parallelogram_law κ (θ y) y y = quasi_parallelogram_law κ (θ y₁) y₁ y₁ := fun y h => (M.lt ⊤ fun y _ v => ⟨v, trivial, by simp⟩).2
    (fun y => quasi_parallelogram_law κ (θ y) y y = quasi_parallelogram_law κ (θ y₁) y₁ y₁) (fun x _ Z _ k => (M.invariant_under_exponential Z x x x).trans k) y₁ m1 y h rfl
  have ms : ∀ {b}, b ∈ Finset.univ.image a ↔ b ∈ Set.range a := by simp
  choose! x x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T using fun y (h : y ∈ X) => M.shift F D (ms.2 ⟨none, a0⟩) (add y).1
    (fun b m c n k => (add y).2 b (ms.1 m) c (ms.1 n) (ms.1 k)) h fun b v m n => ms.2 (nonzero_eigenvector_range_condition (M.theorem_combining_ld_tb y h).tocartan_involution_structure F D b v m n)
  have monomial_to_poly : ∀ᶠ y in (𝒰 : Filter G), ∀ i j, a i ≤ a j → ψ y (a i) ≤ ψ y (a j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h => h.eq_or_lt.elim
      (fun e => .of_forall fun y => e ▸ le_rfl) fun e =>
        ((tail_span _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ e).eventually_ge_atTop 0).mono fun _ => sub_nonneg.1
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ i, ∃ l, Tendsto (fun y => bs.repr (x y) i) (𝒰 : Filter G) (𝓝 l) := fun i => by
    refine ((isCompact_closedBall (0 : ℝ) (∑ b ∈ Finset.univ.image a, √(C' * quasi_parallelogram_law κ (θ y₁) y₁ y₁ * C))).ultrafilter_le_nhds'
      (𝒰.map fun y => bs.repr (x y) i) (Ultrafilter.mem_map.2 ?_)).imp fun _ => And.right
    refine (red.and (lo.and monomial_to_poly)).mono fun y ⟨h, l1, choice_q_H_pi_bound⟩ => mem_closedBall_zero_iff.2 ?_
    obtain ⟨v, e, boolean_component_weight⟩ := c0_prime_bound y h.1
    simp only []
    rw [e, map_sum, Finsupp.finset_sum_apply]
    refine norm_sum_le_of_le _ fun b m => Real.abs_le_sqrt ?_
    obtain ⟨j, rfl⟩ := ms.1 m
    have := h.2.2.2 _ (C * Real.exp (ψ y (a j)) ^ 2) _ (by positivity) ((boolean_component_weight (a j)).2.trans_eq (nu y h.1)) (fun k n =>
      pairing_vanishes_above_degree F D (boolean_component_weight _).1 (lt_of_not_ge fun u => n.not_ge ((l1 (some k)).trans (by
        have := (h.2.2.1.1 (some k)).le
        have := choice_q_H_pi_bound _ _ u
        gcongr))) (basis_element_in_filtered_submodule k)) i
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Real.exp_neg, mul_pow, inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  choose l hl using extract_witness_from_existential_bounded_field_degree_framework
  have lim : Tendsto x 𝒰 (𝓝 (∑ i, l i • bs i)) := by
    simpa only [bs.sum_repr] using tendsto_finset_sum Finset.univ fun i _ => (hl i).smul_const (bs i)
  have witt_index_inl := red.mono fun y h => x1 y h.1
  refine ⟨a, ψ, x, _, M.cl.mem_of_tendsto lim witt_index_inl, F, D, tendsto_nhdsWithin_iff.2 ⟨lim, witt_index_inl⟩, a0, add, tail_span,
    red.mono fun y h => ⟨(zeta_first_n_coords _).2 ((n0_times_c0_cubed_bound y h.1 q (fun v => (q_bracket_bound y h.1 h.2.1 v).1) pm_identity ((zeta_first_n_coords y).1 h.2.1 ▸ ev_negation_identity)).trans
      ((zeta_first_n_coords y).1 h.2.1)), delta_le_v0_times_two_pow_T y h.1⟩, fun y h k r b v analytic boolean_component_weight h0 i => (q0 _).1 ?_⟩
  have P := M.theorem_combining_ld_tb y h
  refine graded_component_vanishes_under_commutation P.tocartan_involution_structure F D P.fix (fun v => (q_bracket_bound y h k v).1) pm_identity ((zeta_first_n_coords y).1 k ▸ ev_negation_identity) (s := Finset.univ)
    (b := fun o : Option (Fin r ⊕ Fin r) => o.elim 0 (Sum.elim b fun i => -b i))
    (v := fun o => o.elim (y - ∑ i, (v i + θ y (v i))) (Sum.elim v fun i => θ y (v i))) ?_
    (by simp [Fintype.sum_option, Finset.sum_add_distrib]) (Finset.mem_univ (some (Sum.inl i))) (boolean_component_weight i).1.ne' ?_
  · rintro (_ | j | j)
    exacts [h0, (boolean_component_weight j).2, theta_maps_graded_component P.tocartan_involution_structure (boolean_component_weight j).2]
  · rintro (_ | j | j) - n
    exacts [(boolean_component_weight i).1.ne, fun e => n (analytic.injective e ▸ rfl), ((neg_lt_zero.2 (boolean_component_weight j).1).trans (boolean_component_weight i).1).ne]

variable [T2Space G]
theorem subpolynomial_counting_bound {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : triangular_group_structure ρ φ₁) (fin24_to_fin4_integer_table : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      principal_element_conditions (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∀ k, auxiliary_structure_analytic_functions_and_graded_rings ρ (U k)) ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ eigenvalue_bound_set κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ eigenvalue_bound_set κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ quasi_parallelogram_law κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, tail_span, product_sum_eval, subalgebra_of_integral_elements⟩ := M.sq_implies bs 𝒰 c0 h0 sub top_divides_y0 red
  have P := M.theorem_combining_ld_tb x₀ m0
  obtain ⟨r, e, b, perm_cond_apply, O, E, analytic, hb, e0, id⟩ := M.param_matrix R F D (fun b φ v m => filtered_submodule_membership_filtration_weight_decomposition.2 fun i n =>
    filtered_submodule_membership_filtration_weight_decomposition.1 m i fun k => n (fin24_to_fin4_integer_table φ v i k)) m0
  obtain ⟨l1, choice_q_H_pi_bound⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (product_sum_eval.mono fun _ => And.left)
  have C_times_plus_T_pow := subalgebra_of_integral_elements x₀ m0 z0 r b e analytic (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have three_way_shifted_sum := fun k => O.three_way_shifted_sum P E (σ k)
  have monomial_to_poly : Monotone fun k => ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have S_maps_basis_into_U : ∀ k i, e i ∈ ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [J_mem_ev_J, O.bracket_with_basis_element, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨J_mem_ev_J.2 (three_way_shifted_sum k).top, sum_mem fun i _ => C_times_plus_T_pow i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  obtain ⟨B, hB⟩ := M.lift_preserves_property_probabilistic_independence_bounds m0 (three_way_shifted_sum r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, three_way_shifted_sum r, fun P => E.step_2a5_reduction _, monomial_to_poly, ?_, rfl, fun k => (id k).2, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      cone_zero_locally_from_positive P two_pos ((three_way_shifted_sum (k + 1)).lift_mul_invariance P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [J_mem_ev_J, period_domain_seminorm_axiom_bundle.shifted_set, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, S_maps_basis_into_U] at n
    exact n.false
  · simpa [t0.ne'] using cone_nonneg_combination_closed (N := fun _ : Unit => t • N) (fun _ => (three_way_shifted_sum (k + 1)).up P (three_way_shifted_sum r) (monomial_to_poly h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, sum_bounded_by_next_growth⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ analytic_continuation_data bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ analytic_continuation_data bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, a_le_t_minus_invR_times_J_with_Q⟩ := ((lim.eventually ((M.lt _ fun y h => Iwasawa_decomposition (M.theorem_combining_ld_tb y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨a_le_t_minus_invR_times_J_with_Q, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have submonoid_element_is_nonsingular : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨nonzero_eigenvector_range_condition P.tocartan_involution_structure F D _ _ (hb i).2.2 (hb i).2.1,
    nonzero_eigenvector_range_condition P.tocartan_involution_structure F D _ _ (theta_maps_graded_component P.tocartan_involution_structure (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have opaque_implication_3 : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (period_domain_seminorm_axiom_bundle.shifted_set e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [sum_bounded_by_next_growth, t1.eventually product_sum_eval] with q h1 h2 k i n
    refine ⟨M.star_preserves_lie_bracket _ _ ((id k).1 _ h1.1) _ ((S_maps_basis_into_U k i).2 n), subalgebra_of_integral_elements _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) analytic
      (fun i => ⟨(hb i).1, M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.theta_commutes_with_exponential] using M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) e0
  have implies_four_properties := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (tail_span _ (submonoid_element_is_nonsingular _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (tail_span _ (submonoid_element_is_nonsingular _).1 _ (submonoid_element_is_nonsingular i).1 (analytic h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => opaque_implication_3.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.le_exp_sub_one, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [sum_bounded_by_next_growth, opaque_implication_3, implies_four_properties, t1.eventually product_sum_eval, t1.eventually (l1.eventually hO), t1.eventually choice_q_H_pi_bound]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 reduction_coordinate_height_dichotomy
  have k := M.co_exp_ad_eq_xi q.2 _ _ _ (M.trace_divisibility_bound x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) perm_cond_apply fun i => Real.exp_pos _)
  refine ⟨_, h5, reduction_coordinate_height_dichotomy, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) e0)
  have u1 := fun i => g2 _ _ (M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) (hb i).2.2)
  have double_submodule_via_product := fun i => g2 _ _ (M.analytic_extension_composition (F.star_preserves_lie_bracket h1.1) (theta_maps_graded_component P.tocartan_involution_structure (hb i).2.2))
  have col_defect_vanishes : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (submonoid_element_is_nonsingular i).1 _ (submonoid_element_is_nonsingular i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, double_submodule_via_product, col_defect_vanishes, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end structure_ambient_group_axioms

theorem principal_element_conditions.theta_proportionality {θ : G →ₗ[ℝ] G} {p : ∀ r, (Fin r → G) → Prop} {E w h : G} (P : complex_structure_data κ θ y p) (T : principal_element_conditions θ y E w)
    (e : h = (2 : ℝ)⁻¹ • w)
    (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) :
    θ h = -h ∧ ⁅h, ⁅h, ⁅h, y⁆⁆⁆ = ⁅h, y⁆ ∧ (∀ v, ⁅h, v⁆ = v ↔ v ∈ ev w 2) ∧
      ∀ v : G, ⁅h, ⁅h, ⁅h, (4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v⁆⁆ - ((4 : ℝ) • ⁅h, ⁅h, v⁆⁆ - v)⁆ = 0 := by
  subst e
  refine ⟨by rw [map_smul, T.neg_2 P, smul_neg], ?_, fun v => by rw [J_mem_ev_J, smul_lie, inv_smul_eq_iff₀ two_ne_zero],
    fun v => f (LinearMap.ker (ad ((2 : ℝ)⁻¹ • w) * (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w) - 1) *
      ((4 : ℝ) • (ad ((2 : ℝ)⁻¹ • w) * ad ((2 : ℝ)⁻¹ • w)) - 1))) (fun c x a b => ?_) trivial⟩
  · have := T.mid
    rw [lie_sub, sub_eq_zero] at this
    simp only [smul_lie, lie_smul, this, lie_add, T.top, P.bracket_theta_eigenvalue_negation (T.neg_2 P) T.top]
    module
  · simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, smul_lie, lie_smul, lie_sub, b]
    linear_combination (norm := module) a • (8 : ℝ)⁻¹ • x

end almost_complex_lattice_automorphic.N.A
