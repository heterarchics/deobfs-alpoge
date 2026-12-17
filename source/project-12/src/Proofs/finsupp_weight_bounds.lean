module
public import Proofs.graded_ideal_witt_constructions
public import Proofs.weighted_finsupp_ideal
import Proofs.finsupp_weight_finiteness

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem bounded_weight_set_finite_partition_series_bounds (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  weight_bounded_set_finiteness.finsupp_weight_bounded_is_finite hw T

theorem finsupp_weight_lower_bound_graded_ideal_witt_constructions (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := weight_bounded_set_finiteness.weight_bounded_set_ncard_lower_bound hw Finset.univ T hT
  rw [weight_bounded_set_finiteness.weight_bounded_set_univ, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem count_scaled (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := weight_bounded_set_finiteness.weight_bounded_set_ncard_upper_bound hw Finset.univ T hT
  rw [weight_bounded_set_finiteness.weight_bounded_set_univ, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def reversed_filtration (v : tree_node_tree_pullback_submodule dep) : tree_node_tree_pullback_submodule dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem dep_pair_involution (v : tree_node_tree_pullback_submodule dep) : reversed_filtration (reversed_filtration v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem weight_map_domain_formula {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem weight_involution_equiv (ω : ι → ℝ) (a : grid_index_type dep) : weighted_finsupp_weight_graded_ideal_witt_constructions p ω (a.mapDomain reversed_filtration) = dual_vector_sum_formula p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (weight_map_domain_formula _ reversed_filtration a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have boolean_component_weight : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [boolean_component_weight, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem ncard_invariant_under_weight_reparam (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : grid_index_type dep | P (dual_vector_sum_formula p ω a) (dual_vector_sum_formula p ω' a)}.ncard = {a : grid_index_type dep | P (weighted_finsupp_weight_graded_ideal_witt_constructions p ω a) (weighted_finsupp_weight_graded_ideal_witt_constructions p ω' a)}.ncard := by
  have hinv : ∀ a : grid_index_type dep, (a.mapDomain reversed_filtration).mapDomain reversed_filtration = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (reversed_filtration ∘ reversed_filtration : tree_node_tree_pullback_submodule dep → tree_node_tree_pullback_submodule dep) = id from funext dep_pair_involution, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain reversed_filtration) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, weight_involution_equiv] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain reversed_filtration, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← weight_involution_equiv, hinv] using hb

private theorem finrank_restrict_support_eq_ncard_graded_ideal_witt_constructions {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem restrict_support_inter {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem finite_weight_below_bound (N : ℝ) : {a : grid_index_type dep | dual_vector_sum_formula p 1 a < N}.Finite :=
  (sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) N).subset fun a (ha : dual_vector_sum_formula p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_decomposition_with_submodule (N : ℝ) (M : Submodule K (computable_with_exp_bound K dep)) :
    Module.finrank K ↥(filtration_submodule_graded_ideal_witt_constructions p dep K N ⊓ M) + Module.finrank K (dual_annihilator_of_submodule p dep K N M) = Module.finrank K (filtration_submodule_graded_ideal_witt_constructions p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrank_complement_ncard {N : ℝ} {M : Submodule K (computable_with_exp_bound K dep)} {s : Set (grid_index_type dep)}
    (h : Module.finrank K ↥(filtration_submodule_graded_ideal_witt_constructions p dep K N ⊓ M) = Module.finrank K ↥(filtration_submodule_graded_ideal_witt_constructions p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (dual_annihilator_of_submodule p dep K N M) = ({a : grid_index_type dep | dual_vector_sum_formula p 1 a < N} \ s).ncard := by
  have h₁ := finrank_decomposition_with_submodule (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (finite_weight_below_bound (p := p) (dep := dep) N)
  have h₃ : filtration_submodule_graded_ideal_witt_constructions p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : grid_index_type dep | dual_vector_sum_formula p 1 a < N} ∩ s) :=
    restrict_support_inter _ _
  have h₄ : Module.finrank K (filtration_submodule_graded_ideal_witt_constructions p dep K N) = {a : grid_index_type dep | dual_vector_sum_formula p 1 a < N}.ncard := finrank_restrict_support_eq_ncard_graded_ideal_witt_constructions _
  rw [h, h₃, h₄, finrank_restrict_support_eq_ncard_graded_ideal_witt_constructions] at h₁
  omega

private theorem finrank_comap_involutive {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrank_bounded_comap_translation (N : ℝ) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) (M : Submodule K (computable_with_exp_bound K dep)) :
    Module.finrank K ↥(filtration_submodule_graded_ideal_witt_constructions p dep K N ⊓ M.comap (alg_ev_map dep K y).toLinearMap) = Module.finrank K ↥(filtration_submodule_graded_ideal_witt_constructions p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K), z + z' = 0 → ∀ Q, alg_ev_map dep K z (alg_ev_map dep K z' Q) = Q := fun z z' h Q => by
    rw [← teichmuller_add_composition, h, teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply]
  exact finrank_comap_involutive (g := (alg_ev_map dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => shift_preserves_weighted_ideal_membership (fun _ => zero_le_one) y)
    (fun _ => shift_preserves_weighted_ideal_membership (fun _ => zero_le_one) (-y)) M

theorem finrank_bounded_eq_ncard (N : ℝ) :
    Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 N) = {a : grid_index_type dep | dual_vector_sum_formula p 1 a < N}.ncard :=
  finrank_restrict_support_eq_ncard_graded_ideal_witt_constructions _

theorem finrank_bounded_alt_eq_ncard (N : ℝ) :
    Module.finrank K (filtration_dual p dep K N) = {a : grid_index_type dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_bounded_eq_ncard]
  exact ncard_invariant_under_weight_reparam 1 1 fun x _ => x < N

theorem finrank_bounded_with_threshold (N : ℝ) (y : main_hypothesis_structure_valuation_geometric_conditions_2 p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (dual_annihilator_of_submodule p dep K N (comap_submodule_graded_ideal_witt_constructions dep K y ω θ)) =
      {a : grid_index_type dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N ∧ weighted_finsupp_weight_graded_ideal_witt_constructions p ω a ≤ θ}.ncard := by
  refine (finrank_complement_ncard (s := {a | θ < dual_vector_sum_formula p ω a}) (finrank_bounded_comap_translation N y _)).trans ?_
  rw [← ncard_invariant_under_weight_reparam 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrank_bounded_lower_threshold (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (dual_annihilator_of_submodule p dep K N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K τ γ)) =
      {a : grid_index_type dep | weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N ∧ γ ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p τ a}.ncard := by
  refine (finrank_complement_ncard (s := {a | dual_vector_sum_formula p τ a < γ}) rfl).trans ?_
  rw [← ncard_invariant_under_weight_reparam 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem finrank_scaling_inequality {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (tree_node_tree_pullback_submodule dep) * Module.finrank K (filtration_dual p dep K N) ≤
      Module.finrank K (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 (θ * N)) := by
  let w : tree_node_tree_pullback_submodule dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * monomial_weight p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (weight_positive_graded_ideal_witt_constructions v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (weight_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : grid_index_type dep | dual_vector_sum_formula p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (tree_node_tree_pullback_submodule dep) / ((Fintype.card (tree_node_tree_pullback_submodule dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : grid_index_type dep | dual_vector_sum_formula p 1 a < N}.ncard ≤ {a : grid_index_type dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : dual_vector_sum_formula p 1 a < N) => ha.le) (bounded_weight_set_finite_partition_series_bounds hw N)
    refine (Nat.cast_le.mpr h₁).trans ((count_scaled hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_bounded_eq_ncard, finrank_bounded_eq_ncard]
  refine le_trans ?_ (finsupp_weight_lower_bound_graded_ideal_witt_constructions hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
