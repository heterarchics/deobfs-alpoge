import Proofs.analytic_stratification_jets

set_option autoImplicit false
noncomputable section
namespace analytic_box_measure_dynamics.finite_cover_structure
open MvPolynomial Filter Topology special_subvariety_dynamical_conjectures analytic_box_measure_dynamics.A analytic_box_measure_dynamics.small_height_approximation
open analytic_box_measure_dynamics.V (isometry_structure eigenvector_equation complex_analytic_structure poly_roots_set)
section
variable {K M d : ℕ} (h : rigid_polynomial_system ℂ K d) (g : rigid_polynomial_system ℂ M d) (β : Fin (M + 1) → Fin (K + 1))
def good_basis_data (W : Set (valuation_ring_structure K)) : Prop := ∃ A, (∃ x ∈ W, eval x A ≠ 0) ∧ ∀ x ∈ W, eval x A ≠ 0 → x ∘ β ∈ g.card_bound_diophantine_height_inequalities → x ∈ isometry_structure {x' ∈ W ∩ h.card_bound_diophantine_height_inequalities | x' ∘ β = x ∘ β}
variable {h}
def matrix_weighted_bound_property (G : jet_data_structure_analytic_stratification_jets h) (Z : Set (extended_pair_structure K G.M)) : Prop := G.H.computable_ideal_bound_exists_computable_ideal_enumeration ((· ∘ Sum.inr) '' Z) ∧ Maximal (fun Z' => admissible_scaling_closure Z' ∧ Z' ⊆ G.Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ (· ∘ Sum.inr) '' Z) Z
end
def holds_for_all_fields (P : ∀ {K M d : ℕ}, rigid_polynomial_system ℂ K d → rigid_polynomial_system ℂ M d → (Fin (M + 1) → Fin (K + 1)) → Prop) : Prop :=
  ∀ K M d (h : rigid_polynomial_system ℂ K d) (g : rigid_polynomial_system ℂ M d) β, 2 ≤ d → (∀ x, h.primrec_fst_of_tuple x ∘ β = g.primrec_fst_of_tuple (x ∘ β)) → P h g β
def zilber_pink_proof : Prop := holds_for_all_fields fun h g β => ∀ W, smooth_proper_scheme_over_field W → is_dense_in h.card_bound_diophantine_height_inequalities W → good_basis_data h g β W
def Cone {ι : Type} (T : Set (ι → ℂ)) : Prop := ∀ x ∈ T, ∀ c : ℂ, c ≠ 0 → c • x ∈ T

def iterative_cone_decomposition : Prop := ∀ A, for_all_tuples_derivations fun f Y => approximation_on_set A f Y → ∃ G : jet_data_structure_analytic_stratification_jets f, compatible_norm_map_structure G.H ∧ ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) →
  ∃ n Z, matrix_weighted_bound_property G Z ∧ (· ∘ Sum.inl) '' Z = f.primrec_fst_of_tuple^[n] '' Y ∧ ∃ p ∈ Z, eval p g ≠ 0
def generic_prop_def_1 : Prop := ∀ H, (∀ A n, W.valuation_property_by_invariant_n H (W.lift_to_sequence A) n) → W.existence_maximal_hereditary H → W.jet_uniqueness_up_to_twist H → iterative_cone_decomposition
def prime_ideal_lifting_existence : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [IsDomain R] [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R] (j : A →ₐ[ℂ] R),
  ∃ g : R, g ≠ 0 ∧ ∀ (P : Ideal R) (q : Ideal A), P.IsPrime → q.IsPrime → g ∉ P → RingHom.ker j ≤ q → q ≤ P.comap j → ∃ P' ≤ P, P'.IsPrime ∧ P'.comap j = q
def prime_filter_and_cone_decomposition_cone_separation_and_decomposition : Prop := (∀ (ι : Type) [Fintype ι] (T : Set (ι → ℂ)) (w : Ideal (place_type_measure_minkowski_constructions ι)), w.IsPrime → (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ w) →
    ∃ q ≤ w, q.IsPrime ∧ (∀ P, (∀ y ∈ T, eval y P = 0) → P ∈ q) ∧ ∃ᶠ y in gen q, y ∈ T) ∧
  ∀ N (T : Set (valuation_ring_structure N)), Cone T → ∀ x ∈ isometry_structure T, x ≠ 0 → ∃ S, smooth_proper_scheme_over_field S ∧ x ∈ S ∧ S ⊆ isometry_structure T ∧ is_dense_in T S
def jet_patch_extension : Prop := ∀ (κ R : Type) [Fintype κ] [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : R →ₐ[ℂ] R) (j : place_type_measure_minkowski_constructions κ →ₐ[ℂ] R) (θ : κ → place_type_measure_minkowski_constructions κ),
  φ.toRingHom.IsIntegral → (bind₁ θ : place_type_measure_minkowski_constructions κ →ₐ[ℂ] place_type_measure_minkowski_constructions κ).toRingHom.IsIntegral → (∀ x, φ (j x) = j (bind₁ θ x)) → ∃ g : R, g ≠ 0 ∧ ∀ (T : Set (κ → ℂ)) (w : Ideal R),
    (∀ s ∈ T, eigenvector_equation (ev θ) s ∧ s ∈ zero_set_of_ideal (RingHom.ker j)) → w.IsPrime → g ∉ w → (∀ P, (∀ y ∈ T, eval y P = 0) → j P ∈ w) → ∀ a ∉ w,
      ∃ P : Ideal R, P.IsPrime ∧ a ∉ P ∧ eigenvector_equation (Ideal.comap φ) P ∧ ∀ Q, (∀ y ∈ T, eval y Q = 0) → j Q ∈ P
def dynamical_system_iterate_cone : Prop := ∀ M D (θ : rigid_polynomial_system ℂ M D), 2 ≤ D → Cone θ.card_bound_diophantine_height_inequalities ∧ (∀ x ∈ θ.card_bound_diophantine_height_inequalities, x ∈ isometry_structure {y | eigenvector_equation θ.primrec_fst_of_tuple y ∧ ∃ c : ℂ, c ≠ 0 ∧ y = c • x}) ∧
  ∀ n, (∀ x, θ.primrec_fst_of_tuple^[n] x ∈ θ.card_bound_diophantine_height_inequalities ↔ x ∈ θ.card_bound_diophantine_height_inequalities) ∧ ∃ θ' : rigid_polynomial_system ℂ M (D ^ n), θ'.primrec_fst_of_tuple = θ.primrec_fst_of_tuple^[n] ∧ (0 < n → θ'.card_bound_diophantine_height_inequalities = θ.card_bound_diophantine_height_inequalities)
def product_dynamical_system_cone_property : Prop := ∀ N M D (g : rigid_polynomial_system ℂ N D) (θ : rigid_polynomial_system ℂ M D) (Δ : Set (extended_pair_structure N M)), 2 ≤ D → admissible_scaling_closure Δ → (∀ p ∈ Δ, Sum.elim (g.primrec_fst_of_tuple (p ∘ .inl)) (θ.primrec_fst_of_tuple (p ∘ .inr)) ∈ Δ) →
  ∀ y ∈ g.card_bound_diophantine_height_inequalities, is_dense_in θ.card_bound_diophantine_height_inequalities {s | Sum.elim y s ∈ Δ}
def eigenvalue_countable_decomposition : Prop := algebraic_relation_preserved fun H => Std H → (∀ p v (c : ℂ), fderiv ℂ H.Φ p v = c • H.Φ p → v = 0) ∧ ∃ 𝒟 : Set ((V.V H × V.U H) ≃ᵃ[ℂ] V.V H × V.U H), 𝒟.Countable ∧
  (∀ γ ∈ 𝒟, ∀ p, ∃ c : ℂ, H.Φ (γ p) = c • H.Φ p) ∧ ∀ p p' (c : ℂ), H.Φ p' = c • H.Φ p → ∃ γ ∈ 𝒟, p' = γ p
def dynamical_height_existence : Prop := V.alg_closed_field_property fun E _ _ _ => ∀ (X : Set E) k, IsClosed X → IsClosed {q | ∃ L : Submodule ℂ E, Module.finrank ℂ L = k ∧ ∀ v ∈ L, q + v ∈ X}
def standard_h_preimage_decomposition : Prop := algebraic_relation_preserved fun H => Std H → ∀ S p, H.computable_ideal_bound_exists_computable_ideal_enumeration S → H.Φ p ∈ S → ∃ p₀ L, complex_analytic_structure H S p₀ L ∧ p - p₀ ∈ L
def closure_intersection_property : Prop := algebraic_relation_preserved fun H => ∀ (z z' : V.V H) L L', poly_roots_set H z → poly_roots_set H z' → T.real_span_condition H L → T.real_span_condition H L' → ∀ x, x - z ∈ L → x - z' ∈ L' → x ∈ closure {y | poly_roots_set H y ∧ y - z ∈ L ∧ y - z' ∈ L'}
def image_in_cone_intersection : Prop := algebraic_relation_preserved fun {_ _ θ _} H => ∀ S S' p₀ p₁ L L' p, complex_analytic_structure H S p₀ L → complex_analytic_structure H S' p₁ L' → p - p₀ ∈ L → p - p₁ ∈ L' → H.Φ p ∈ isometry_structure (θ.card_bound_diophantine_height_inequalities ∩ S ∩ S')
def eigenvector_cone_membership : Prop := algebraic_relation_preserved fun {_ _ θ B} H => Std H → compatible_norm_map_structure H → ∀ S T, H.computable_ideal_bound_exists_computable_ideal_enumeration S → T ⊆ B → Cone T → (∀ x ∈ isometry_structure T, x ≠ 0 → x ∈ T) → is_dense_in θ.card_bound_diophantine_height_inequalities T →
  ∀ x ∈ S ∩ T, (∃ p, ∃ c : ℂ, x = c • H.Φ p) → x ∈ isometry_structure {y ∈ S ∩ T | eigenvector_equation θ.primrec_fst_of_tuple y}
def invariant_diagonal_intersection : Prop := holds_for_all_fields fun {_ M _} h g β => ∀ G : jet_data_structure_analytic_stratification_jets h, (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → let Δ := rule_pair_list ℂ M G.M ∩ isometry_structure ((· ∘ Sum.map β id) '' G.Γ)
  admissible_scaling_closure Δ ∧ (· ∘ Sum.inr) '' Δ ⊆ G.B ∧ ∀ p ∈ Δ, Sum.elim (g.primrec_fst_of_tuple^[G.j] (p ∘ .inl)) (G.θ.primrec_fst_of_tuple (p ∘ .inr)) ∈ Δ
def evaluation_nonvanishing_membership : Prop := holds_for_all_fields fun h g β => ∀ G : jet_data_structure_analytic_stratification_jets h, compatible_norm_map_structure G.H → (∃ p ∈ G.Γ, p ∘ .inl ∘ β ≠ 0) → ∃ a, (∃ p ∈ G.Γ, eval p a ≠ 0) ∧ ∀ Z, matrix_weighted_bound_property G Z → ∃ e, (∃ p ∈ Z, eval p e ≠ 0) ∧
  ∀ p ∈ Z, eval p (a * e) ≠ 0 → p ∘ .inl ∘ β ∈ g.card_bound_diophantine_height_inequalities → p ∘ .inl ∈ isometry_structure {x ∈ (· ∘ Sum.inl) '' Z ∩ h.card_bound_diophantine_height_inequalities | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}
def nonvanishing_implies_relation : Prop := holds_for_all_fields fun {K _ _} h g β => ∀ L (Z : Set (extended_pair_structure K L)) a, admissible_scaling_closure Z → (∃ p ∈ Z, eval p a ≠ 0) → (∀ p ∈ Z, eval p a ≠ 0 → p ∘ .inl ∘ β ∈ g.card_bound_diophantine_height_inequalities →
  p ∘ .inl ∈ isometry_structure {x ∈ (· ∘ Sum.inl) '' Z ∩ h.card_bound_diophantine_height_inequalities | ∃ c : ℂ, x ∘ β = c • p ∘ .inl ∘ β}) → good_basis_data h g β ((· ∘ Sum.inl) '' Z)
def hermitian_form_existence : Prop := holds_for_all_fields fun h g β => ∀ W n, smooth_proper_scheme_over_field W → good_basis_data h g β (h.primrec_fst_of_tuple^[n] '' W) → good_basis_data h g β W

theorem int (ex : height_realization_exists) (sum_is_type_fn : P.uniform_property_transfer) (amf_construction : iterative_cone_decomposition) (hs : evaluation_nonvanishing_membership) (downward_map : nonvanishing_implies_relation) (pu : hermitian_form_existence) : zilber_pink_proof := by
  intro K M d h g β hd o W w D
  by_cases z : ∀ x ∈ W, x ∘ β = 0
  · exact ⟨1, w.1.2.1.imp fun _ m => ⟨m, by simp⟩, fun x m _ _ P q => D P (fun y n => q y ⟨n.symm, (z y n.2).trans (z x m).symm⟩) x m⟩
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, t, hG⟩ := amf_construction A K d h W hd w (sum_is_type_fn A K d h W hd w D)
  have it : ∀ n x, h.primrec_fst_of_tuple^[n] x ∘ β = 0 → x ∘ β = 0 := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n ih => exact fun x e => g.factorial_from_nonvanishing _ (congrFun ((o x).symm.trans (ih _ e)))
  obtain ⟨a, a0, ha⟩ := hs K M d h g β hd o G t (by
    obtain ⟨n, Z, m, e, -⟩ := hG 1 (G.hyp.2.2.1.1.2.1.imp fun _ m => ⟨m, by simp⟩)
    by_contra k
    refine z fun x hx => it n x ?_
    obtain ⟨p, q, r⟩ := e.ge ⟨x, hx, rfl⟩
    exact by_contra fun s => k ⟨p, m.2.1.2.1 q, fun u => s (r ▸ u)⟩)
  obtain ⟨n, Z, m, e, p, p1, p2⟩ := hG a a0
  obtain ⟨b, ⟨q, field_extension_valuation_closure, existence_of_t_and_pi⟩, hb⟩ := ha Z m
  refine pu K M d h g β hd o W n w (e ▸ downward_map K M d h g β hd o _ Z _ m.2.1.1 (by_contra fun k => ?_) hb)
  exact (m.2.1.1.1.2.2 a b fun y s => by_contra fun u => k ⟨y, s, u⟩).elim (fun u => p2 (u p p1)) fun u => existence_of_t_and_pi (u q field_extension_valuation_closure)

end analytic_box_measure_dynamics.finite_cover_structure
