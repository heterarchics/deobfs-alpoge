import Proofs.nondegenerate_polynomial
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic
namespace iterated_tower_bounds
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ}

theorem adjugate_matrix_from_b (p q : Submodule ℂ S) [FiniteDimensional ℂ q] (T : Module.End ℂ S) (hm : ∀ u ∈ p, T u ∈ q) (hi : ∀ u ∈ p, T u = 0 → u = 0) :
    Module.finrank ℂ p ≤ Module.finrank ℂ q :=
  LinearMap.finrank_le_finrank_of_injective (f := T.restrict hm) (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, hu⟩ h
    exact Subtype.ext (hi u hu (congrArg Subtype.val h)))

theorem ex (H : Module.End ℂ S) [FiniteDimensional ℂ (LinearMap.range H)] (ha : ∀ u v, ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ) (hi : ∀ u, H (H u) = H u) :
    ∃ b : Fin (Module.finrank ℂ (LinearMap.range H)) → S, Orthonormal ℂ b ∧ ∀ u, H u = ∑ i, ⟪b i, u⟫_ℂ • b i := by
  let e := stdOrthonormalBasis ℂ (LinearMap.range H)
  refine ⟨fun i => (e i : S), e.orthonormal.comp_linearIsometry (LinearMap.range H).subtypeₗᵢ, fun u => ?_⟩
  have h1 := congrArg Subtype.val (e.sum_repr' ⟨H u, u, rfl⟩)
  rw [Submodule.coe_sum] at h1
  refine h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨z, hz⟩ := (e i).2
  have h2 : H (e i : S) = e i := by rw [← hz, hi]
  rw [Submodule.coe_smul, Submodule.coe_inner]
  change ⟪(e i : S), H u⟫_ℂ • (e i : S) = _
  rw [← ha, h2]

theorem co {b : Fin r → S} (o : Orthonormal ℂ b) (β : Fin r → ℂ) (i : Fin r) : ⟪b i, ∑ j, β j • b j⟫_ℂ = β i := o.inner_right_fintype β i

theorem galois_topology_filter {b : Fin r → S} (o : Orthonormal ℂ b) (β : Fin r → ℂ) : ‖∑ j, β j • b j‖ ^ 2 = ∑ j, ‖β j‖ ^ 2 := by
  have h : ⟪∑ j, β j • b j, ∑ j, β j • b j⟫_ℂ = ∑ j, ((‖β j‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, co o, Complex.conj_mul']
    push_cast
    rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖∑ j, β j • b j‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖β j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← h]
    push_cast
    rfl
  exact_mod_cast h'

theorem projection_fixes_span {H : Module.End ℂ S} {b : Fin r → S} (o : Orthonormal ℂ b) (f : ∀ u, H u = ∑ i, ⟪b i, u⟫_ℂ • b i) (β : Fin r → ℂ) :
    H (∑ j, β j • b j) = ∑ j, β j • b j := by
  rw [f]
  exact Finset.sum_congr rfl fun i _ => by rw [co o]

theorem basis_matrix_construction {H : Module.End ℂ S} {b : Fin r → S} (o : Orthonormal ℂ b) (f : ∀ u, H u = ∑ i, ⟪b i, u⟫_ℂ • b i) (j : Fin r) : H (b j) = b j := by
  rw [f, Finset.sum_eq_single j (fun i _ hi => by rw [o.inner_eq_zero hi, zero_smul]) (by simp), orthonormal_iff_ite.1 o j j]
  simp

theorem valuation_subring_not_mem_iff {H : Module.End ℂ S} {b₁ : Fin r → S} (o : Orthonormal ℂ b₁) (f : ∀ u, H u = ∑ i, ⟪b₁ i, u⟫_ℂ • b₁ i) (b : Fin r → S) (T : Module.End ℂ S)
    (β : Fin r → ℂ) : ∑ i, ‖((Matrix.of fun i j => ⟪b₁ i, T (b j)⟫_ℂ) *ᵥ β) i‖ ^ 2 = ‖H (T (∑ j, β j • b j))‖ ^ 2 := by
  rw [f, galois_topology_filter o]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [map_sum, inner_sum]
  change ∑ j, ⟪b₁ i, T (b j)⟫_ℂ * β j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem probability_x {H : Module.End ℂ S} {b₁ : Fin r → S} (f : ∀ u, H u = ∑ i, ⟪b₁ i, u⟫_ℂ • b₁ i) (y : Module.End ℂ S) (v u : Fin r → S)
    (ratio_le_sum_cross : ∀ i, H (v i) = v i) (hu : ∀ j, H (u j) = u j) (i j : Fin r) :
    ((Matrix.of fun k i => ⟪b₁ k, v i⟫_ℂ)ᴴ * (Matrix.of fun k l => ⟪b₁ k, y (b₁ l)⟫_ℂ) * (Matrix.of fun l j => ⟪b₁ l, u j⟫_ℂ)) i j = ⟪v i, y (u j)⟫_ℂ := by
  have e : ⟪v i, y (u j)⟫_ℂ = ⟪∑ k, ⟪b₁ k, v i⟫_ℂ • b₁ k, y (∑ l, ⟪b₁ l, u j⟫_ℂ • b₁ l)⟫_ℂ := by rw [← f, ← f, ratio_le_sum_cross, hu]
  rw [e, map_sum, inner_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, sum_inner, Matrix.mul_apply, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left]
  rfl

theorem one_2 {b : Fin r → S} (o : Orthonormal ℂ b) : (Matrix.of fun k l => ⟪b k, (1 : Module.End ℂ S) (b l)⟫_ℂ) = 1 := by
  ext k l
  rw [Matrix.one_apply]
  exact orthonormal_iff_ite.1 o k l

theorem bound_card_product_function_space (b : Fin r → S) {x x' : Module.End ℂ S} (a : ∀ u v, ⟪x u, v⟫_ℂ = ⟪u, x' v⟫_ℂ) :
    (Matrix.of fun i j => ⟪b i, x (b j)⟫_ℂ)ᴴ = Matrix.of fun i j => ⟪b i, x' (b j)⟫_ℂ := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← a]
  exact inner_conj_symm _ _

theorem h_is_idempotent (h : cone_polynomial_data S) (u : S) : h.H (h.H u) = h.H u := by
  have sp : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  have a1 : h.H (h.D (h.D' (h.G u))) = 0 := LinearMap.congr_fun h.HD _
  have a2 : h.H (h.D' (h.D (h.G u))) = 0 := LinearMap.congr_fun h.h_d_prime_zero _
  have := congrArg h.H sp
  rwa [map_add, map_add, a1, a2, add_zero, add_zero] at this
end iterated_tower_bounds
open iterated_tower_bounds

theorem composition_theorem_ax_cost_function : perturbation_solvability → solution_norm_estimate → inner_product_approximation_bound_fock_space_operator_algebra → pair_nonvanishing_indexed_family := by
  intro hE hN hP S _ _
  refine ⟨fun h r hr => ?_, fun h h₁ P P' x x' A A' δ N => ?_⟩
  · subst hr
    have := h.fin
    exact ex h.H h.weight_split_5 (h_is_idempotent h)
  obtain ⟨⟨U, hU⟩, inj⟩ := hE S h h₁ P P' x x' A A' δ N
  obtain ⟨⟨V, hV⟩, -⟩ := hE S h.swap_2 h₁.swap_2 P' P (-x') (-x) A' A δ N.swap_2
  have pair := fun β β' (hβ : h.H β = β) (hβ' : h.H β' = β') => hP S h h₁ P P' x x' A A' δ N β β' (U β) (V β') hβ hβ' (hU β hβ).1 (hV β' hβ').1
  have hV2 : ∀ β, h.H β = β → h₁.H (V β) = V β := fun β hβ => (hV β hβ).2
  have mem : ∀ (g : cone_polynomial_data S), ∀ u ∈ LinearMap.range g.H, g.H u = u := by
    rintro g _ ⟨z, rfl⟩
    exact h_is_idempotent g z
  have pair_zero_eq_eq := h.fin
  have f1 := h₁.fin
  refine ⟨le_antisymm (adjugate_matrix_from_b _ _ h.H (fun u _ => ⟨u, rfl⟩) fun u hu => inj u (mem h₁ u hu))
    (adjugate_matrix_from_b _ _ U (fun u hu => ⟨U u, (hU u (mem h u hu)).2⟩) fun u hu h0 => ?_), fun r b b₁ hb hb₁ => ?_⟩
  · have := (pair u u (mem h u hu) (mem h u hu)).1
    rw [h0, inner_zero_right] at this
    exact inner_self_eq_zero.1 this.symm
  obtain ⟨o, f⟩ := hb
  obtain ⟨o₁, f₁⟩ := hb₁
  have key := fun y => probability_x f₁ y (fun i => V (b i)) (fun j => U (b j)) (fun i => hV2 _ (basis_matrix_construction o f i)) fun j => (hU _ (basis_matrix_construction o f j)).2
  have tr : (matrix_of_D_r_w b x)ᴴ = matrix_of_D_r_w b x' := bound_card_product_function_space b N.shift.adj
  have n1 : ∀ (T : Module.End ℂ S) β, squared_norm_vector (matrix_of_D_r_w b T *ᵥ β) = ‖h.H (T (∑ j, β j • b j))‖ ^ 2 := fun T β => valuation_subring_not_mem_iff o f b T β
  have real_combined_power_bound : ∀ (T : Module.End ℂ S) β, squared_norm_vector ((Matrix.of fun i j => ⟪b₁ i, T (b j)⟫_ℂ) *ᵥ β) = ‖h₁.H (T (∑ j, β j • b j))‖ ^ 2 := fun T β => valuation_subring_not_mem_iff o₁ f₁ b T β
  have degree_triple : ∀ β, squared_norm_vector β = ‖∑ j, β j • b j‖ ^ 2 := fun β => (galois_topology_filter o β).symm
  refine ⟨Matrix.of fun l j => ⟪b₁ l, U (b j)⟫_ℂ, Matrix.of fun k i => ⟪b₁ k, V (b i)⟫_ℂ, ⟨?_, fun β => ?_, fun β => ?_⟩, fun y c hy hc i j => ?_⟩
  · ext i j
    have := key 1 i j
    rw [one_2 o₁, Matrix.mul_one] at this
    refine this.trans ((pair _ _ (basis_matrix_construction o f j) (basis_matrix_construction o f i)).1.trans ?_)
    rw [Matrix.one_apply]
    exact orthonormal_iff_ite.1 o i j
  · rw [tr, real_combined_power_bound, n1, n1, degree_triple β, (hU _ (projection_fixes_span o f β)).2]
    exact hN S h h₁ P P' x x' A A' δ N _ _ (projection_fixes_span o f β) (hU _ (projection_fixes_span o f β)).1
  · rw [tr, real_combined_power_bound, n1, n1, degree_triple β, hV2 _ (projection_fixes_span o f β)]
    have : ‖V (∑ j, β j • b j)‖ ^ 2 ≤ ‖∑ j, β j • b j‖ ^ 2 + ‖h.H (-x (∑ j, β j • b j))‖ ^ 2 - ‖h.H (-x' (∑ j, β j • b j))‖ ^ 2 +
        20 * δ ^ 3 * ‖∑ j, β j • b j‖ ^ 2 := hN S h.swap_2 h₁.swap_2 P' P (-x') (-x) A' A δ N.swap_2 _ _ (projection_fixes_span o f β) (hV _ (projection_fixes_span o f β)).1
    rwa [map_neg, map_neg, norm_neg, norm_neg] at this
  · have := (pair _ _ (basis_matrix_construction o f j) (basis_matrix_construction o f i)).2 y c hy hc
    rw [o.1 i, o.1 j, mul_one, mul_one, ← key y i j] at this
    exact this
end derivation_frame_existence.spectral_sl2_analytic
