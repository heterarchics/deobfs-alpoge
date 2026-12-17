module
public import Proofs.weighted_degree_components
public import Proofs.weighted_finsupp_ideal
import Proofs.weight_bounded_set_finiteness

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

private theorem factorial_times_product_positive (hw : ∀ v, 0 < w v) : (0 : ℝ) < (Fintype.card σ).factorial * ∏ v, w v :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (Finset.prod_pos fun v _ => hw v)

theorem bounded_weight_set_finite_partition_series_bounds (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  weight_bounded_set_finiteness.log_determinant_bound_finite_place hw T

theorem strict_weight_bound_ncard (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have h := weight_bounded_set_finiteness.card_factorial_weight_lower_bound hw Finset.univ T hT
  rw [weight_bounded_set_finiteness.weight_bounded_set_univ_eq, Finset.card_univ] at h
  rwa [div_le_iff₀ (factorial_times_product_positive hw), mul_comm]

theorem B_bound (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have h := weight_bounded_set_finiteness.card_factorial_weight_upper_bound hw Finset.univ T hT
  rw [weight_bounded_set_finiteness.weight_bounded_set_univ_eq, Finset.card_univ] at h
  rwa [le_div_iff₀ (factorial_times_product_positive hw), mul_comm]

end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

def reversed_projection (v : tree_node_tree_pullback_submodule dep) : tree_node_tree_pullback_submodule dep :=
  ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem decrement_second_component_involutive (v : tree_node_tree_pullback_submodule dep) : reversed_projection (reversed_projection v) = v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  exact Subtype.ext (by simp only [reversed_projection, Prod.mk.injEq, true_and]; omega)

private theorem weight_map_domain_eq {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  simp [Finsupp.weight_single]

omit [Fintype ι] [DecidableEq ι] in
private theorem omega_decrement_ratio (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule dep) :
    ω (reversed_projection v).1.1 / (p : ℝ) ^ (reversed_projection v).1.2 = ω v.1.1 * dvd_map p v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1 - k) * (p : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [reversed_projection, dvd_map, e]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem weight_mapDomain_decrement_identity (ω : ι → ℝ) (a : spanning_communicator_condition dep) :
    weighted_finsupp_weight_graded_ideal_witt_constructions p ω (a.mapDomain reversed_projection) = degree_2 p ω a := by
  rw [weighted_finsupp_weight_graded_ideal_witt_constructions, weight_map_domain_eq, degree_2, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [omega_decrement_ratio]

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_invariance_under_weight_reparam (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : spanning_communicator_condition dep | P (degree_2 p ω a) (degree_2 p ω' a)}.ncard =
      {a : spanning_communicator_condition dep | P (weighted_finsupp_weight_graded_ideal_witt_constructions p ω a) (weighted_finsupp_weight_graded_ideal_witt_constructions p ω' a)}.ncard := by
  have hff : ∀ a : spanning_communicator_condition dep, (a.mapDomain reversed_projection).mapDomain reversed_projection = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show reversed_projection ∘ reversed_projection = id from funext decrement_second_component_involutive, Finsupp.mapDomain_id]
  have e : {a : spanning_communicator_condition dep | P (degree_2 p ω a) (degree_2 p ω' a)} =
      (·.mapDomain reversed_projection) ⁻¹' {a | P (weighted_finsupp_weight_graded_ideal_witt_constructions p ω a) (weighted_finsupp_weight_graded_ideal_witt_constructions p ω' a)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, weight_mapDomain_decrement_identity]
  rw [e, Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hff)
    fun a _ => ⟨_, hff a⟩]

private theorem restrictSupport_finrank_eq_ncard {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K s), Nat.card_coe_set_eq]

private theorem restrictSupport_inf_eq_restrictSupport_inter {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := by
  ext Q
  simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

omit [DecidableEq ι] in
private theorem finite_weight_sublevel_set (N : ℝ) : {a : spanning_communicator_condition dep | degree_2 p 1 a < N}.Finite :=
  (sublevel_set_finite_graded_ideal_witt_constructions_4 (p := p) N).subset fun _ (ha : degree_2 p 1 _ < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_decomposition_bounded_weight (N : ℝ) (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) :
    Module.finrank K ↥(forall_D_t_T_o_m_x_R p dep K N ⊓ M) + Module.finrank K (dual_annihilator_of_submodule p dep K N M) =
      Module.finrank K (forall_D_t_T_o_m_x_R p dep K N) := by
  have hc : M.comap (forall_D_t_T_o_m_x_R p dep K N).subtype = (forall_D_t_T_o_m_x_R p dep K N ⊓ M).comap (forall_D_t_T_o_m_x_R p dep K N).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [dual_annihilator_of_submodule, ← Subspace.finrank_add_finrank_dualAnnihilator_eq (M.comap (forall_D_t_T_o_m_x_R p dep K N).subtype)]
  congr 1; rw [hc]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

omit [DecidableEq ι] in
private theorem finrank_complement_eq_setdiff_ncard {N : ℝ} {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {s : Set (spanning_communicator_condition dep)}
    (h : Module.finrank K ↥(forall_D_t_T_o_m_x_R p dep K N ⊓ M) =
      Module.finrank K ↥(forall_D_t_T_o_m_x_R p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (dual_annihilator_of_submodule p dep K N M) = ({a : spanning_communicator_condition dep | degree_2 p 1 a < N} \ s).ncard := by
  have h1 := finrank_decomposition_bounded_weight (p := p) N M
  have h2 : Module.finrank K ↥(forall_D_t_T_o_m_x_R p dep K N) = {a : spanning_communicator_condition dep | degree_2 p 1 a < N}.ncard :=
    restrictSupport_finrank_eq_ncard _
  have h3 : Module.finrank K ↥(forall_D_t_T_o_m_x_R p dep K N ⊓ restrictSupport K s) =
      ({a : spanning_communicator_condition dep | degree_2 p 1 a < N} ∩ s).ncard := by
    rw [forall_D_t_T_o_m_x_R, weight_lt_submodule_graded_ideal_witt_constructions_2, restrictSupport_inf_eq_restrictSupport_inter, restrictSupport_finrank_eq_ncard]
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {a : spanning_communicator_condition dep | degree_2 p 1 a < N} s
    (finite_weight_sublevel_set N)
  omega

private theorem finrank_comap_inverse_eq {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap g f (LinearMap.ext hgf) (LinearMap.ext hfg)
  have hm : (U ⊓ M).map (e : V →ₗ[K] V) = U ⊓ M.comap f := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact ⟨fun h => ⟨hgf x ▸ hg _ h.1, h.2⟩, fun h => ⟨hf x h.1, h.2⟩⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrank_bounded_weight_comap_eq (N : ℝ) (y : triplet_structure p ι K) (M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) :
    Module.finrank K ↥(forall_D_t_T_o_m_x_R p dep K N ⊓ M.comap (transpose_2 dep K y).toLinearMap) =
      Module.finrank K ↥(forall_D_t_T_o_m_x_R p dep K N ⊓ M) := by
  have h1 : ∀ z : triplet_structure p ι K, ∀ Q, transpose_2 dep K z (transpose_2 dep K (-z) Q) = Q := fun z Q => by
    rw [← ahs_additive, add_neg_cancel, one_zero_id, AlgHom.id_apply]
  have hnn : ∀ l, (0 : ℝ) ≤ (1 : ι → ℝ) l := fun _ => zero_le_one
  refine finrank_comap_inverse_eq (g := (transpose_2 dep K (-y)).toLinearMap) (h1 y) (fun Q => ?_)
    (fun _ => mem_set2_mul_preserves_grade hnn y) (fun _ => mem_set2_mul_preserves_grade hnn (-y)) M
  have h2 := h1 (-y) Q
  rw [neg_neg] at h2
  exact h2

theorem finrank_bounded_eq_ncard (N : ℝ) :
    Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) = {a : spanning_communicator_condition dep | degree_2 p 1 a < N}.ncard :=
  restrictSupport_finrank_eq_ncard _

theorem finrank_filtration_dual_eq_ncard (N : ℝ) :
    Module.finrank K (filtration_dual p dep K N) = {a : spanning_communicator_condition dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N}.ncard := by
  rw [show Module.finrank K (filtration_dual p dep K N) = Module.finrank K (forall_D_t_T_o_m_x_R p dep K N) from
    Subspace.dual_finrank_eq, forall_D_t_T_o_m_x_R, finrank_bounded_eq_ncard]
  exact ncard_invariance_under_weight_reparam 1 1 fun x _ => x < N

theorem finrank_eq_counting_upper_bound (N : ℝ) (y : triplet_structure p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (dual_annihilator_of_submodule p dep K N (comap_submodule_graded_ideal_witt_constructions dep K y ω θ)) =
      {a : spanning_communicator_condition dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N ∧ weighted_finsupp_weight_graded_ideal_witt_constructions p ω a ≤ θ}.ncard := by
  rw [finrank_complement_eq_setdiff_ncard (M := comap_submodule_graded_ideal_witt_constructions dep K y ω θ) (s := {a | θ < degree_2 p ω a})
    (finrank_bounded_weight_comap_eq N y (weight_gt_submodule p dep K ω θ))]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (ncard_invariance_under_weight_reparam 1 ω fun x z => x < N ∧ z ≤ θ)

theorem finrank_eq_counting_lower_bound (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (dual_annihilator_of_submodule p dep K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K τ γ)) =
      {a : spanning_communicator_condition dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N ∧ γ ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p τ a}.ncard := by
  rw [finrank_complement_eq_setdiff_ncard (M := weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K τ γ) (s := {a | degree_2 p τ a < γ}) rfl]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (ncard_invariance_under_weight_reparam 1 τ fun x z => x < N ∧ γ ≤ z)

theorem rank_lower_bound_with_factor {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N)
    (hb : (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (tree_node_tree_pullback_submodule dep) * Module.finrank K (filtration_dual p dep K N) ≤
      Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 (θ * N)) := by
  set w : tree_node_tree_pullback_submodule dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * dvd_map p v
  have hw : ∀ v, 0 < w v := fun v => by simpa [w] using weight_positive_graded_ideal_witt_constructions (p := p) v
  have hs : 0 ≤ ∑ v, w v ∧ ∑ v, w v ≤ N := by
    refine ⟨Finset.sum_nonneg fun v _ => (hw v).le,
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simpa using hb)⟩
    simpa [w] using weight_coeff_le_one (p := p) v
  have hA : (Module.finrank K (filtration_dual p dep K N) : ℝ) ≤
      {a : spanning_communicator_condition dep | Finsupp.weight w a ≤ N}.ncard := by
    rw [show Module.finrank K (filtration_dual p dep K N) = Module.finrank K (forall_D_t_T_o_m_x_R p dep K N) from
      Subspace.dual_finrank_eq, forall_D_t_T_o_m_x_R, finrank_bounded_eq_ncard]
    exact_mod_cast Set.ncard_le_ncard (fun a (ha : degree_2 p 1 a < N) => ha.le)
      (bounded_weight_set_finite_partition_series_bounds hw N)
  rw [finrank_bounded_eq_ncard]
  set b := Fintype.card (tree_node_tree_pullback_submodule dep)
  have hc := (factorial_times_product_positive hw).le
  calc _ ≤ (θ / 2) ^ b * ((2 * N) ^ b / (b.factorial * ∏ v, w v)) := by
        gcongr
        exact (hA.trans (B_bound hw hN.le)).trans (by gcongr <;> linarith)
    _ = (θ * N) ^ b / (b.factorial * ∏ v, w v) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        ring
    _ ≤ _ := strict_weight_bound_ncard hw (mul_pos hθ hN)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
