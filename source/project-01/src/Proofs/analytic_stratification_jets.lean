import Proofs.polynomial_dynamical_dichotomy
import Proofs.valuation_approximation_chain
import Proofs.generic_property_transfer

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.small_height_approximation
open MvPolynomial Filter Topology special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A
open Function (Injective Surjective Bijective)
abbrev valuation_ring_structure (N : ℕ) := Fin (N + 1) → ℂ
abbrev extended_pair_structure (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
structure jet_data_structure_analytic_stratification_jets {N d : ℕ} (f : rigid_polynomial_system ℂ N d) where
  (j M : ℕ)
  θ : rigid_polynomial_system ℂ M (d ^ j)
  B : Set (valuation_ring_structure M)
  H : abelian_function_data θ B
  Γ : Set (extended_pair_structure N M)
  hyp : 1 ≤ j ∧ Std H ∧ admissible_scaling_closure Γ ∧ (∀ p ∈ Γ, Sum.elim (f.primrec_fst_of_tuple^[j] (p ∘ .inl)) (θ.primrec_fst_of_tuple (p ∘ .inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1
section
variable {N d : ℕ} {f : rigid_polynomial_system ℂ N d} (G : jet_data_structure_analytic_stratification_jets f)
def jet_data_structure_analytic_stratification_jets.X : Set (valuation_ring_structure N) := (· ∘ Sum.inl) '' G.Γ
def jet_data_structure_analytic_stratification_jets.CompatibleResidueMapClass (Y : Set (valuation_ring_structure N)) (Z : Set (extended_pair_structure N G.M)) : Prop := let S := (· ∘ Sum.inr) '' Z
  admissible_scaling_closure Z ∧ Z ⊆ G.Γ ∧ (· ∘ Sum.inl) '' Z = Y ∧ dim Y + dim G.B = dim S + dim G.X ∧ G.H.computable_ideal_bound_exists_computable_ideal_enumeration S ∧ is_dense_in (⋃ k, G.θ.primrec_fst_of_tuple^[k] '' S) G.B ∧
    ∃ 𝒜 : Set (AffineSubspace ℂ (V.V G.H × V.U G.H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, Module.finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, G.H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def jet_data_structure_analytic_stratification_jets.auxiliary_sequence_data (Y : Set (valuation_ring_structure N)) (x : valuation_ring_structure N) : Prop := ∃ (σ : E (dim G.X) → valuation_ring_structure N) (l : E (dim G.X) → V.V G.H × V.U G.H) (L : Submodule ℂ (V.V G.H × V.U G.H)),
  AnalyticAt ℂ σ 0 ∧ AnalyticAt ℂ l 0 ∧ σ 0 = x ∧ Injective (fderiv ℂ σ 0) ∧ Surjective (fderiv ℂ l 0) ∧ (∀ᶠ w in 𝓝 0, Sum.elim (σ w) (G.H.Φ (l w)) ∈ G.Γ) ∧
    map σ (𝓝[{w | l w - l 0 ∈ L}] 0) = 𝓝[Y] x ∧ base_to_add_hom Y x = fderiv ℂ σ 0 '' {v | fderiv ℂ l 0 v ∈ L}
end
def for_all_tuples_derivations (P : ∀ {N d : ℕ}, rigid_polynomial_system ℂ N d → Set (valuation_ring_structure N) → Prop) : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) Y, 2 ≤ d → smooth_proper_scheme_over_field Y → P f Y
def main_inductive_claim_analytic_stratification_jets : Prop := ∀ A, for_all_tuples_derivations fun f Y => approximation_on_set A f Y → ∃ G : jet_data_structure_analytic_stratification_jets f, ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) → ∃ n Z, G.CompatibleResidueMapClass (f.primrec_fst_of_tuple^[n] '' Y) Z ∧ ∃ p ∈ Z, eval p g ≠ 0
def hypotheses_imply_main_claim : Prop := ∀ H, (∀ A n, W.valuation_property_by_invariant_n H (W.lift_to_sequence A) n) → W.existence_maximal_hereditary H → W.jet_uniqueness_up_to_twist H → main_inductive_claim_analytic_stratification_jets
def smooth_implies_ratio_property : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (place_type_measure_minkowski_constructions ι)) k, tree_node_tree_pullback_submodule p k → ∃ w ∉ p, ∀ x ∈ zero_set_of_ideal p, eval x w ≠ 0 → ∃ γ : E k → ι → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧
  Injective (fderiv ℂ γ 0) ∧ map γ (𝓝 0) = 𝓝[zero_set_of_ideal p] x ∧ ∀ v, v ∈ Set.range (fderiv ℂ γ 0) ↔ ∀ P ∈ p, ∑ i, eval x (pderiv i P) * v i = 0
def stable_set_condition : Prop := for_all_tuples_derivations fun f Y => (∀ n, smooth_proper_scheme_over_field (f.primrec_fst_of_tuple^[n] '' Y) ∧ dim (f.primrec_fst_of_tuple^[n] '' Y) = dim Y ∧ ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 →
    Bijective (fderiv ℂ f.primrec_fst_of_tuple^[n] x) → fderiv ℂ f.primrec_fst_of_tuple^[n] x '' base_to_add_hom Y x = base_to_add_hom (f.primrec_fst_of_tuple^[n] '' Y) (f.primrec_fst_of_tuple^[n] x)) ∧
  (∀ Y', smooth_proper_scheme_over_field Y' → Y ⊆ Y' → dim Y' ≤ dim Y → Y = Y') ∧ ∀ x ∈ Y, ∀ O ∈ 𝓝[Y] x, is_dense_in O Y
def periodic_orbit_condition : Prop := for_all_tuples_derivations fun f Y => ∀ x ∈ f.special_tangent_set Y, x ≠ 0 → (∀ k, Bijective (fderiv ℂ f.primrec_fst_of_tuple^[k] x)) ∧ ∃ a, ∃ π > 0, ∀ b ≥ a, ∀ k, ∃ c : ℂ, c ≠ 0 ∧
  f.primrec_fst_of_tuple^[b + π * k] x = c • f.primrec_fst_of_tuple^[b] x ∧ fderiv ℂ f.primrec_fst_of_tuple^[b + π * k] x '' base_to_add_hom Y x = fderiv ℂ f.primrec_fst_of_tuple^[b] x '' base_to_add_hom Y x
def stratification_existence : Prop := ∀ N d (f : rigid_polynomial_system ℂ N d) (G : jet_data_structure_analytic_stratification_jets f), 2 ≤ d → ∃ g, (∃ p ∈ G.Γ, eval p g ≠ 0) ∧ ∀ Y Z, G.CompatibleResidueMapClass Y Z → (∃ p ∈ Z, eval p g ≠ 0) →
  ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 → G.auxiliary_sequence_data Y x
def polynomial_step_bound : Prop := ∀ N M k (Γ : Set (extended_pair_structure N M)) (γ : ℕ → E k → valuation_ring_structure N) (η : ℕ → E k → valuation_ring_structure M) x, admissible_scaling_closure Γ → dim Γ = k + 1 →
  (∀ i, AnalyticAt ℂ (γ i) 0 ∧ AnalyticAt ℂ (η i) 0 ∧ γ i 0 = x ∧ Injective (fderiv ℂ (γ i) 0) ∧ ∀ᶠ w in 𝓝 0, Sum.elim (γ i w) (η i w) ∈ Γ) →
    ∃ i i', i < i' ∧ ∃ h : E k → E k, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ ∀ᶠ w in 𝓝 0, γ i' w = γ i (h w) ∧ ∃ c : ℂ, η i' w = c • η i (h w)
def emptiness_of_extension : Prop := for_all_tuples_derivations fun f Y => ∀ (G : jet_data_structure_analytic_stratification_jets f) x, x ∈ Y → G.auxiliary_sequence_data Y x → x ∈ f.special_tangent_set Y → f.exterior_clifford_module_structure Y
def approximation_descent : Prop := for_all_tuples_derivations fun f Y => is_dense_in (f.special_tangent_set Y) Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.primrec_fst_of_tuple^[n] x)) ∧ is_dense_in f.card_bound_diophantine_height_inequalities Y ∧
  ∀ n, is_dense_in (f.special_tangent_set (f.primrec_fst_of_tuple^[n] '' Y)) (f.primrec_fst_of_tuple^[n] '' Y)
def bijective_deriv_implies_extension : Prop := for_all_tuples_derivations fun f Y => f.exterior_clifford_module_structure Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.primrec_fst_of_tuple^[n] x)) → is_dense_in (f.special_tangent_set Y) Y
def standard_hypothesis_implies_property : Prop := algebraic_relation_preserved fun {_ _ θ _} H => Std H → ∀ S, H.computable_ideal_bound_exists_computable_ideal_enumeration S → ∀ m > 0, ∀ c : ℂ, H.φ ^ m = c • 1 → θ.exterior_clifford_module_structure S
def gluing_property : Prop := for_all_tuples_derivations fun f Y => ∀ (G : jet_data_structure_analytic_stratification_jets f) Z, G.CompatibleResidueMapClass Y Z → G.θ.exterior_clifford_module_structure ((· ∘ Sum.inr) '' Z) → f.exterior_clifford_module_structure Y

theorem iterate_image_preserves_property {N d n : ℕ} {f : rigid_polynomial_system ℂ N d} {Y} (h : f.exterior_clifford_module_structure (f.primrec_fst_of_tuple^[n] '' Y)) : f.exterior_clifford_module_structure Y :=
  let ⟨a, b, l, e⟩ := h
  ⟨a + n, b + n, by omega, by simpa only [Function.iterate_add, Set.image_comp] using e⟩
theorem main_theorem_complex_dynamics (ex : height_realization_exists) (sum_is_type_fn : P.uniform_property_transfer) (amf_construction : main_inductive_claim_analytic_stratification_jets) (pu : stable_set_condition) (ch : stratification_existence) (en : emptiness_of_extension) (eval_composed_with_w_nonzero : approximation_descent) (make_tuple : bijective_deriv_implies_extension) : main_equivalence_conjecture := by
  refine fun N d f hd Y y => ⟨fun h => ?_, fun h => make_tuple N d f Y hd y h.1 h.2⟩
  obtain ⟨b, p, q⟩ := eval_composed_with_w_nonzero N d f Y hd y h
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := amf_construction A N d f Y hd y (sum_is_type_fn A N d f Y hd y p)
  obtain ⟨g, g_at_base, hg⟩ := ch N d f G hd
  obtain ⟨n, Z, o, z⟩ := hG g g_at_base
  obtain ⟨w, ⟨u, h_indep_4, u0⟩, hw⟩ := hg _ Z o z
  refine ⟨iterate_image_preserves_property (n := n) (by_contra fun t => u0 (q n w (fun x hx => by_contra fun k => t ?_) u h_indep_4)), b⟩
  exact en N d f _ hd ((pu N d f Y hd y).1 n).1 G x hx.2 (hw x hx.2 k) hx.1
theorem alternative_main_theorem (ex : height_realization_exists) (sum_is_type_fn : P.uniform_property_transfer) (amf_construction : main_inductive_claim_analytic_stratification_jets) (pu : stable_set_condition) (sp : standard_hypothesis_implies_property) (cross_product_pair_polynomial_degree_height_tower : gluing_property) : main_alternative := by
  intro N d f hd Y y p
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := amf_construction A N d f Y hd y (sum_is_type_fn A N d f Y hd y p)
  obtain ⟨j, st, bi, scalar_mul_filtration_step, on, half_rank⟩ := G.hyp
  obtain ⟨n, Z, o, -⟩ := hG 1 (bi.1.2.1.imp fun _ h => ⟨h, by simp⟩)
  refine or_iff_not_imp_right.2 fun t => iterate_image_preserves_property (cross_product_pair_polynomial_degree_height_tower N d f _ hd ((pu N d f Y hd y).1 n).1 G Z o (by_contra fun k => t ?_))
  exact ⟨n, G.j, G.M, G.θ, G.B, G.H, G.Γ, j, bi, scalar_mul_filtration_step, on, half_rank, o.2.2.1 ▸ Set.image_mono o.2.1,
    fun m hm c e => k (sp _ _ _ _ G.H (hd.trans (Nat.le_self_pow (by omega) d)) st _ o.2.2.2.2.1 m hm c e)⟩

end analytic_box_measure_dynamics.small_height_approximation
