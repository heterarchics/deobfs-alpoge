import Proofs.block_matrix_pairing_commute
import Proofs.homogeneous_bilinear_decomposition
import Proofs.lie_algebra_embedding
import Proofs.analytic_derivations_independence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.G.weighted_homogeneous_constructions
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.solution_constraints MvPolynomial
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n}

variable (D U) in
def nz : nat_le_mul_class D.n := ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin
theorem nz_membership_iff_ad_stability {x : vec_2 D.n ℚ} : x ∈ nz D U ↔ ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U := by
  simp only [nz, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun u _ => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_mem_iff]
theorem nz_real_extension_membership {y : vec_2 D.n ℝ} : y ∈ real_span_lie (nz D U) ↔ ∀ u ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe u ∈ real_span_lie U := by
  simp only [L.toR_mem_span_toR, nz_membership_iff_ad_stability, ad_map_linear_eq]
  exact ⟨fun h u a φ => h φ u a, fun h φ u a => h u a φ⟩
variable (D U) in
def to_onnf_abbrev : nat_le_mul_class (D.n + D.n) := ((nz D U).comap (LinearMap.fst ℚ _ _) ⊓ U.comap (LinearMap.snd ℚ _ _ - LinearMap.fst ℚ _ _)).map (matrix_sum_linear_map ℚ)
theorem mem_saturated_char {a b : vec_2 D.n ℚ} : vec_concat a b ∈ to_onnf_abbrev D U ↔ a ∈ nz D U ∧ b - a ∈ U :=
  ⟨fun ⟨p, h, e⟩ => by
    obtain ⟨rfl, rfl⟩ := (sum_embedding_injective p.1 a p.2 b).1 e
    exact h, fun h => ⟨(a, b), h, rfl⟩⟩
theorem pairing_in_span_group_iff {a b : vec_2 D.n ℝ} : vec_concat a b ∈ real_span_lie (to_onnf_abbrev D U) ↔ a ∈ real_span_lie (nz D U) ∧ b - a ∈ real_span_lie U := by
  have e : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ vec_concat a b = vec_concat (φ ∘ a) (φ ∘ b) := fun φ => sum_embedding_map_commutes a b φ
  have e' : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (b - a) = φ ∘ b - φ ∘ a := fun φ => funext fun i => φ.map_sub _ _
  simp only [L.toR_mem_span_toR, e, e', mem_saturated_char, forall_and]
theorem sub_preserved_under_diagonal_difference (h : D.Sub U) : (diag_combine D D).Sub (to_onnf_abbrev D U) := fun x hx z hz => by
  obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D.n) x
  obtain ⟨a', b', rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D.n) z
  obtain ⟨c, d⟩ := mem_saturated_char.1 hx
  obtain ⟨c', d'⟩ := mem_saturated_char.1 hz
  have e : ad (graph_subalgebra D.L D.L) ℚ (vec_concat a b) *ᵥ vec_concat a' b' = vec_concat (ad D.L ℚ a *ᵥ a') (ad D.L ℚ b *ᵥ b') := by rw [ad_blockDiag_decomp, block_diag_mul_vec]
  refine e.symm ▸ mem_saturated_char.2 ⟨nz_membership_iff_ad_stability.2 fun u hu => ?_, ?_⟩
  · rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (nz_membership_iff_ad_stability.1 c _ (nz_membership_iff_ad_stability.1 c' u hu)) (nz_membership_iff_ad_stability.1 c' _ (nz_membership_iff_ad_stability.1 c u hu))
  · have : ad D.L ℚ b *ᵥ b' - ad D.L ℚ a *ᵥ a' =
        ad D.L ℚ (b - a) *ᵥ (b' - a') + ad D.L ℚ a *ᵥ (b' - a') - ad D.L ℚ a' *ᵥ (b - a) := by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie a', ad_subtractive_simultaneous_diagonalization_lie]
      simp only [sub_mulVec, mulVec_sub]
      abel
    rw [this]
    exact sub_mem (add_mem (h _ d _ d') (nz_membership_iff_ad_stability.1 c _ d')) (nz_membership_iff_ad_stability.1 c' _ d)
theorem fiber_membership_via_diagonal_difference {y a b : vec_2 D.n ℝ} (h : D.compatible_tau_lie U y) : vec_concat a b ∈ (diag_combine D D).shifted_set (to_onnf_abbrev D U) (vec_concat y y) ↔ D.compatible_tau_lie U a ∧ b ∈ D.shifted_set U a := by
  have m := nz_real_extension_membership.2 h.2.2
  have e : (vec_concat a b - vec_concat y y ∈ real_span_lie (to_onnf_abbrev D U)) ↔ a ∈ real_span_lie (nz D U) ∧ b - a ∈ real_span_lie U := by
    rw [sum_embedding_sub, pairing_in_span_group_iff, sub_sub_sub_cancel_right, Submodule.sub_mem_iff_left _ m]
  exact ⟨fun k => ⟨⟨((product_domain_iff a b).1 k.1).1, h.2.1, nz_real_extension_membership.1 (e.1 k.2).1⟩, ((product_domain_iff a b).1 k.1).2, (e.1 k.2).2⟩,
    fun k => ⟨(product_domain_iff a b).2 ⟨k.1.1, k.2.1⟩, e.2 ⟨nz_real_extension_membership.2 k.1.2.2, k.2.2⟩⟩⟩
theorem divided_power_fiber_characterization (lv : F.theta_abelian_variety_heights) {M : ℕ} (h3 : 3 ∣ M) {y p q : vec_2 D.n ℝ} (h : D.compatible_tau_lie U y) :
    vec_concat p q ∈ jet_universe_contains_special_set ((diag_combine D D).tag_of M) ((diag_combine D D).shifted_set (to_onnf_abbrev D U) (vec_concat y y)) ↔
      ∃ a, D.compatible_tau_lie U a ∧ p ∈ jet_universe_contains_special_set (D.tag_of M) {a} ∧ q ∈ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U a) := by
  constructor
  · rintro ⟨γ, g, u, hu, e⟩
    obtain ⟨α, c, β, d, rfl⟩ := (mem_special_subset_iff_pair lv h3 γ).1 g
    obtain ⟨a, b, rfl⟩ := sumElimReindex_surjective (n := D.n) (n' := D.n) u
    obtain ⟨e1, e2⟩ := (sum_embedding_injective _ _ _ _).1 (e.trans (action_pair_decompose α β a b))
    exact ⟨a, ((fiber_membership_via_diagonal_difference h).1 hu).1, ⟨α, c, a, rfl, e1⟩, β, d, b, ((fiber_membership_via_diagonal_difference h).1 hu).2, e2⟩
  · rintro ⟨a, k, ⟨α, c, _, rfl, rfl⟩, β, d, b, hb, rfl⟩
    exact ⟨pair_height_add α β, (mem_special_subset_iff_pair lv h3 _).2 ⟨α, c, β, d, rfl⟩, vec_concat _ b, (fiber_membership_via_diagonal_difference h).2 ⟨k, hb⟩, (action_pair_decompose α β _ b).symm⟩

theorem rel (ch : N.arc_relation_property) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) (base : divisibility_base_property) (alg : master_axioms) : definable_lattice_transfer := by
  intro D M κ _ θ 𝒯 m0 ad_J_is_idempotent_cubed B U
  by_cases ex : ∃ y, D.compatible_tau_lie U y
  swap
  · exact ⟨{1}, 0, fun y h => (ex ⟨y, h⟩).elim, fun p _ q _ a b _ _ =>
      ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim, fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨y, h⟩ := ex
  obtain ⟨r, Θ, 𝒮, E⟩ := base (diag_combine D D) M m0 ad_J_is_idempotent_cubed
  have fiber_norm_scaling : (diag_combine D D).compatible_tau_lie (to_onnf_abbrev D U) (vec_concat y y) := L.strong_implies_weak_condition ⟨(product_domain_iff y y).2 ⟨h.1, h.1⟩, sub_preserved_under_diagonal_difference h.2.1,
    pairing_in_span_group_iff.2 ⟨nz_real_extension_membership.2 h.2.2, by rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨T, hT, eT⟩ := (alg _ M _ Θ 𝒮 m0 ad_J_is_idempotent_cubed E _ _ fiber_norm_scaling).1.1
  obtain ⟨k, kappa_injective, triple_y_one_one_y_inv⟩ := B.full
  obtain ⟨l, -, lift_to_zmod_p_pow⟩ := E.full
  have key : ∀ F ∈ T, ∃ f : MvPolynomial (κ ⊕ κ) ℂ, ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (eval (Sum.elim (a • θ p) (b • θ q)) f = 0 ↔ F (vec_concat p q) = 0) := fun F hF => by
    obtain ⟨j, P, hP, -, rfl⟩ := hT hF
    have theta_specialization : (diag_combine D D).symplectic_change_of_basis M (k * (l * j)) fun u => eval (Θ u) (P ^ k) := by
      rw [show k * (l * j) = l * (j * k) by ring]
      exact (lift_to_zmod_p_pow _ _).2 ⟨_, hP.pow k, fun _ _ => rfl⟩
    obtain ⟨N, Q, R, ho, e⟩ := interpolation_on_finset D.X D.X θ θ (fun p q => eval (Θ (vec_concat p q)) (P ^ k)) (l * j) (l * j)
      (fun q hq => (triple_y_one_one_y_inv _ _).1 (fiberwise_class_left ch cn lv ad_J_is_idempotent_cubed theta_specialization hq)) fun p hp => (triple_y_one_one_y_inv _ _).1 (fiberwise_class_right ch cn lv ad_J_is_idempotent_cubed theta_specialization hp)
    refine ⟨∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i), fun p hp q hq a b a0 index_three => ?_⟩
    have : eval (Sum.elim (a • θ p) (b • θ q)) (∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i)) =
        (a * b) ^ (l * j) * eval (Θ (vec_concat p q)) P ^ k := by
      rw [← map_pow, show eval (Θ (vec_concat p q)) (P ^ k) = _ from e p hp q hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, hom_preserves_smul (ho i).1, hom_preserves_smul (ho i).2, mul_pow]
      ring
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero a0 index_three)), pow_eq_zero_iff kappa_injective.ne']
  choose! f hf using key
  obtain ⟨𝓡, e⟩ := IsNoetherian.noetherian (Ideal.span (f '' T))
  refine ⟨𝓡, D.product_height U y, fun x k => (maximizer_dominates h k.1).antisymm (maximizer_dominates k h.1), fun p hp q hq a b a0 index_three => ?_⟩
  have s : ∀ S : Set (MvPolynomial (κ ⊕ κ) ℂ), (∀ g ∈ S, eval (Sum.elim (a • θ p) (b • θ q)) g = 0) ↔
      Ideal.span S ≤ RingHom.ker (eval (Sum.elim (a • θ p) (b • θ q))) := fun S =>
    ⟨fun h => Ideal.span_le.2 fun g m => RingHom.mem_ker.2 (h g m), fun h g m => RingHom.mem_ker.1 (h (Ideal.subset_span m))⟩
  refine ((s 𝓡).trans ?_).trans (divided_power_fiber_characterization lv ad_J_is_idempotent_cubed h)
  rw [show Ideal.span (𝓡 : Set _) = Ideal.span (f '' T) from e, ← s, eT, Set.forall_mem_image]
  exact ⟨fun k => ⟨(product_domain_iff p q).2 ⟨hp, hq⟩, fun F hF => (hf F hF p hp q hq a b a0 index_three).1 (k hF)⟩,
    fun k F hF => (hf F hF p hp q hq a b a0 index_three).2 (k.2 F hF)⟩

end almost_complex_lattice_automorphic.G.weighted_homogeneous_constructions
