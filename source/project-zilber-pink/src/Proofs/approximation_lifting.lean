import Proofs.p_adic_valuation_galois_2
import Proofs.hensel_lifting_deformation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix MvPowerSeries

variable {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p}
section
variable {L : ℕ} (a a' : matrix_degree_bounded.refined_local_solution_data e.w 𝒞 e.s L) {A : Type} [CommRing A]
def lift_approximation_property (φ : A →+* A) (G : sq_matrix e.s.N A) (x : a.R →+* A) (k : sq_matrix e.s.N A) : Prop :=
  ∃ φ₀, matrix_degree_bounded.Lift a φ₀ ∧ compatible_family_truncated_gauge_approximation p e.H e.μ ⊤ (e.prod_pow_units a φ₀) φ G x k
def ideal_congruence_condition (I : Ideal A) (x x' : a.R →+* A) (Y : sq_matrix e.s.N A) : Prop := ∀ φ₀, weight_decomposition_data e.H (e.prod_pow_units a φ₀) I x x' Y
def uniformly_for_all_pairs (P : triplet_structure e) (x : a.R →+* e.W) (h : sq_matrix e.s.N e.K) (k : sq_matrix e.s.N e.W) : Prop :=
  ∃ E₀, a.is_pull_family (e.ι.comp x) P.y E₀ ∧ P.E = e.C (h * k.map e.W.subtype) * E₀
def frame_ring_homomorphism_structure (N : ℕ) (κ : sq_matrix D.n (contraction_like_map p)) (j : e.W →+* A) (x : a.R →+* A) (x'' : a'.R →+* A) (Γ : sq_matrix e.s.N A) : Prop :=
  ∃ x' Y, ideal_congruence_condition a' (Ideal.span {(p : A)}) x'' x' Y ∧ pairing_with_nu_definition e N a a' κ j x x' (Y * Γ)
variable (r : PerfectoidData e.toLoc)
def rep_compatible_with_ring_map (P : triplet_structure e) (h : sq_matrix e.s.N e.K) (G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) (f : a.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (k : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) : Prop :=
  lift_approximation_property a r.φ₁ G f k ∧ uniformly_for_all_pairs a P (constantCoeff.comp f) h (k.map constantCoeff)
def composed_joint_approximation (N : ℕ) (κ : sq_matrix D.n (contraction_like_map p)) (f : a.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (f' : a'.R →+* diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) (Γ : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) : Prop :=
  frame_ring_homomorphism_structure a a' N κ (r.ι.comp C) (r.ι.comp f) (r.ι.comp f') (Γ.map r.ι)
end
structure local_data_structure_p_adic_valuation_galois_2 (r : PerfectoidData e.toLoc) (N : ℕ) where
  b : sq_matrix e.s.N e.K
  h : sq_matrix e.s.N e.K
  h' : sq_matrix e.s.N e.K
  G : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)
  G' : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)
  Γ : sq_matrix e.s.N (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)
  ok : iterated_pair_data e.toLoc r ⊤ N b h h' G G' Γ
def period_domain_seminorm_axiom_bundle (P : triplet_structure e) (h b : sq_matrix e.s.N e.K) : Prop := ∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, strict_weight_vanishing e.H e.μ k ∧ structure_special_element_closure_congruence P (h * k) b
variable {r : PerfectoidData e.toLoc} {N : ℕ} (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N)
def local_data_structure_p_adic_valuation_galois_2.matrix_reduction_relation {L : ℕ} (a a' : matrix_degree_bounded.refined_local_solution_data e.w 𝒞 e.s L) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (P Q : triplet_structure e) : Prop :=
  a ∈ e.𝒜 L ∧ a' ∈ e.𝒜 L ∧ P.a ∈ unit_approximation_set D p 3 ∧ Q.a ∈ unit_approximation_set D p 3 ∧ ∃ f k f' k', constantCoeff.comp f = x ∧ constantCoeff.comp f' = x' ∧
    rep_compatible_with_ring_map a r P 𝔞.h 𝔞.G f k ∧ rep_compatible_with_ring_map a' r Q (e.iterated_twist 𝔞.b N 𝔞.h') (𝔞.G'.map (r.φ₁ ^ N : _ →+* _)) f' k' ∧
    composed_joint_approximation a a' r N (Q.a * P.a⁻¹) f f' (k'⁻¹ * exponent_q_P r.φ₁ 𝔞.G 𝔞.Γ N * k)
def local_data_structure_p_adic_valuation_galois_2.shift_le_x (M : ℕ) (P Q : triplet_structure e) : Prop := ∃ P' Q' a a' x x', Eq P P' ∧ Eq Q Q' ∧ 𝔞.matrix_reduction_relation (L := 3 * M ^ 2) a a' x x' P' Q'
def local_data_structure_p_adic_valuation_galois_2.good_tuple_structure_polynomial_representation_and_determinant_solvers (P Q : triplet_structure e) : Prop := period_domain_seminorm_axiom_bundle P 𝔞.h 𝔞.b ∧ period_domain_seminorm_axiom_bundle Q (e.iterated_twist 𝔞.b N 𝔞.h') 𝔞.b ∧ ∀ M : ℕ, M.Coprime p → 𝔞.shift_le_x M P Q
variable (r) in
def constant_gamma_eta (N : ℕ) (P : triplet_structure e) (h' : sq_matrix e.s.N e.K) (Q : triplet_structure e) : Prop := ∃ (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) (P₁ Q₁ : triplet_structure e), approx_pair_polynomial_approximation_bounds_2 P P₁ ∧ approx_pair_polynomial_approximation_bounds_2 Q₁ Q ∧
  (∃ h, structure_special_element_closure_congruence Q h 𝔞.b) ∧ e.equivalence_mod_G h' 𝔞.h' ∧ 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P₁ Q₁
def lift_predicate_to_family (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D 𝒞 p), PerfectoidData e.toLoc → ℕ → Prop) : Prop :=
  uniformly_eventually_holds_p_adic_valuation_galois_2 fun e c => ∀ r, Q e r c

def congruence_transfer_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  matrix_degree_bounded.Over c a' η g 1 → lift_compatibility_condition e a φ x G → IsUnit (restricted_submatrix_determinant e.H e.μ G) → e7_structure e c j x' →
  pairing_with_nu_definition e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → pairing_with_nu_definition e N a c κ j x x' Γ
def base_change_and_descent_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ → bounded_coefficient_condition_bounded_growth_radical e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → bounded_coefficient_condition_bounded_growth_radical e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ) ∧
    (truncation_cone_approximation p β → IsRegular (p : B) → pairing_with_nu_definition e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → pairing_with_nu_definition e N a a' κ j x x' Γ)) ∧
  (pairing_with_nu_definition e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), pairing_with_nu_definition e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (p_adic_complete_regular p A → bounded_coefficient_condition_bounded_growth_radical e N a a' κ j x x' Γ ∧ strict_weight_vanishing e.H e.μ Γ) ∧ (∀ κ', p_adic_approximation_p_adic_valuation_galois_2 L κ κ' → pairing_with_nu_definition e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ unit_approximation_set D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ unit_approximation_set D p 3 →
      matrix_degree_bounded.multiplier_structure D D d α → matrix_degree_bounded.multiplier_structure D D d α' → matrix_degree_bounded.Over a b η g α → matrix_degree_bounded.Over a' b' η' g' α' → κ' * semiconj_map p α = semiconj_map p α' * κ →
      pairing_with_nu_definition e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def over_morphism_lift_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → matrix_degree_bounded.multiplier_structure D D d α →
  matrix_degree_bounded.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, p_adic_complete_regular p A → Lift p φ →
    (lift_approximation_property a φ G x (k * g.1.map x) ↔ lift_approximation_property b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) x x' →
    ideal_congruence_condition a I x x' Y → ideal_congruence_condition b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def frame_rank_factorization : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => (∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α x x₀, matrix_degree_bounded.Over a b η g α →
    RingHom.comp x η = e.ι.comp x₀ → ∃ x₁, x = e.ι.comp x₁) ∧
  ∀ (P : triplet_structure e) h b G₀, period_domain_seminorm_axiom_bundle P h b → e.unit_congruence_pair ⊤ b h G₀ → P.a ∈ unit_approximation_set D p 3 → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E,
    a.is_pull_family x P.y E → ∃ x₀ k, x = e.ι.comp x₀ ∧ uniformly_for_all_pairs a P x₀ h k ∧ lift_approximation_property a e.sigma_on_W G₀ x₀ k
def local_solution_existence_property : Prop := lift_predicate_to_family fun {_ _ p _} e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, composed_joint_approximation a a' r N κ f f' (k'⁻¹ * Γ * k) → p_adic_field_data p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), weight_condition_and_lattice_diff e.H ⊤ l ∧ strict_weight_vanishing e.H e.μ l) →
  r.cross_term_type ⊤ j Γ → 2 * j ≤ d → ∀ (i : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, cell_lifting_data (Ideal.span {π}) (i.comp f') x' ∧ ideal_congruence_condition a' (Ideal.span {u}) (i.comp f') x' Y ∧
    pairing_with_nu_definition e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.set_indicator_representation d t ev → ∃ α y, principal_element_conditions e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def approximation_extension_property_p_adic_valuation_galois_2 : Prop := lift_predicate_to_family fun {D _ p _} e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) (P : triplet_structure e), period_domain_seminorm_axiom_bundle P 𝔞.h 𝔞.b → P.a ∈ unit_approximation_set D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.is_pull_family (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.matrix_reduction_relation a a' x x' P Q
def approximation_stability_property : Prop := lift_predicate_to_family fun {D _ p _} e r _ => ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) L, ∀ a a' x x' P Q, 𝔞.matrix_reduction_relation (L := 3 * L) a a' x x' P Q → L.Coprime p →
  (∀ L' d, ∀ b ∈ e.𝒜 (3 * L'), ∀ b' ∈ e.𝒜 (3 * L'), ∀ η g α η' g' α' θ (P' Q' : triplet_structure e), Nat.Coprime d p → L' * d ^ 2 ∣ L →
    matrix_degree_bounded.multiplier_structure D D d α → matrix_degree_bounded.multiplier_structure D D d α' → matrix_degree_bounded.Over a b η g α → matrix_degree_bounded.Over a' b' η' g' α' → P'.a ∈ unit_approximation_set D p 3 → Q'.a ∈ unit_approximation_set D p 3 →
    P'.y = matrix_degree_bounded.transpose_2 α P.y ∧ P'.a = semiconj_map p α * P.a * θ ∧ P'.E * matrix_degree_bounded.le_pow_base_bound α = P.E → Q'.y = matrix_degree_bounded.transpose_2 α' Q.y ∧ Q'.a = semiconj_map p α' * Q.a * θ ∧
    Q'.E * matrix_degree_bounded.le_pow_base_bound α' = Q.E → 𝔞.matrix_reduction_relation b b' (x.comp η) (x'.comp η') P' Q') ∧
  (∀ c ∈ e.𝒜 (3 * L), ∀ η g x'' E, matrix_degree_bounded.Over c a' η g 1 → RingHom.comp x'' η = x' → c.is_pull_family (e.ι.comp x'') Q.y E → 𝔞.matrix_reduction_relation a c x x'' P Q) ∧
  ∀ k ∈ unit_approximation_set D p (3 * L), 𝔞.matrix_reduction_relation a a' x x' P (Q.mul_preservation k)
def approximation_uniqueness_property : Prop := lift_predicate_to_family fun {D _ p _} e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) L a a₁ a₂ x x₁ x₂ P Q₁ Q₂, L.Coprime p →
  𝔞.matrix_reduction_relation (L := 3 * L) a a₁ x x₁ P Q₁ → 𝔞.matrix_reduction_relation a a₂ x x₂ P Q₂ → ∃ k ∈ unit_approximation_set D p (3 * L), Eq Q₁ (Q₂.mul_preservation k)
def approximation_from_pair_property : Prop := lift_predicate_to_family fun {D _ p _} e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) (M : ℕ) (P Q : triplet_structure e), M.Coprime p → period_domain_seminorm_axiom_bundle P 𝔞.h 𝔞.b → 𝔞.shift_le_x M P Q →
  P.a ∈ unit_approximation_set D p 3 → Q.a ∈ unit_approximation_set D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.is_pull_family x P.y E → a'.is_pull_family x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.matrix_reduction_relation a a' x₀ x₀' P Q
def unique_solution_existence_property : Prop := lift_predicate_to_family fun e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) (P : triplet_structure e), period_domain_seminorm_axiom_bundle P 𝔞.h 𝔞.b → (∃ Q, 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q) ∧
  ∀ Q Q', 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q → 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q' → Eq Q Q'
def transfer_principle_theta_series_lie_algebra : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => main_inductive_structure_p_adic_valuation_galois_2 e → uniform_predicate_hypothesis e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ unit_approximation_set D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, p_adic_complete_regular p B → Lift p ψ →
  truncation_cone_approximation p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  lift_compatibility_condition e a ψ x G → lift_compatibility_condition e a' ψ x' G' → IsUnit (restricted_submatrix_determinant e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → main_arithmetic_geometry_results e.H e.μ ⊤ Z →
  strict_weight_vanishing e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  frame_ring_homomorphism_structure a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → frame_ring_homomorphism_structure a a' N κ i x x' Γ
def solution_independence_property : Prop := lift_predicate_to_family fun e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N (𝔞 𝔟 : local_data_structure_p_adic_valuation_galois_2 r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q → 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q
def period_axiom : Prop := lift_predicate_to_family fun e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) P Q P' Q' h h' G₀', 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q → approx_pair_polynomial_approximation_bounds_2 P P' → approx_pair_polynomial_approximation_bounds_2 Q Q' → period_domain_seminorm_axiom_bundle P' h 𝔞.b →
  e.unit_congruence_pair ⊤ 𝔞.b h' G₀' → e.equivalence_mod_G 𝔞.h' h' → period_domain_seminorm_axiom_bundle Q' (e.iterated_twist 𝔞.b N h') 𝔞.b → ∃ 𝔟 : local_data_structure_p_adic_valuation_galois_2 r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers P' Q'
def pair_stability_property : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e _ => ∀ (P : triplet_structure e) h b, (period_domain_seminorm_axiom_bundle P h b → (∃ G, e.unit_congruence_pair ⊤ b h G) ∧ (∀ Q, Eq P Q → period_domain_seminorm_axiom_bundle Q h b) ∧
    (∀ η ∈ e.good_p_adic_elements, period_domain_seminorm_axiom_bundle (P.mul_preservation η) h b) ∧ ∀ N h' G, e.unit_congruence_pair ⊤ b h' G → e.unit_congruence_pair ⊤ b (e.iterated_twist b N h') (G.map (e.sigma_on_W ^ N : _ →+* _))) ∧
  ∀ h' G, structure_special_element_closure_congruence P h b → e.equivalence_mod_G h h' → e.unit_congruence_pair ⊤ b h' G → ∃ Q, approx_pair_polynomial_approximation_bounds_2 P Q ∧ period_domain_seminorm_axiom_bundle Q h' b
def solution_galois_compatibility_property : Prop := lift_predicate_to_family fun e r _ => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) P Q, 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q → (∀ η ∈ e.good_p_adic_elements, 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers (P.mul_preservation η) (Q.mul_preservation η)) ∧
  ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤, ∃ 𝔟 : local_data_structure_p_adic_valuation_galois_2 r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers (P.apply_group_element_at_index g) (Q.apply_group_element_at_index g)
def equivariant_lift_property : Prop := lift_predicate_to_family fun e r _ => ∀ N (𝔞 : local_data_structure_p_adic_valuation_galois_2 r N) P Q P' Q', 𝔞.good_tuple_structure_polynomial_representation_and_determinant_solvers P Q → compatible_data e.v.σ P P' → compatible_data e.v.σ Q Q' →
  ∃ 𝔟 : local_data_structure_p_adic_valuation_galois_2 r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.good_tuple_structure_polynomial_representation_and_determinant_solvers P' Q'
def bounded_inverse_property : Prop := lift_predicate_to_family fun {_ _ p _} e r c => main_inductive_structure_p_adic_valuation_galois_2 e → ∀ N P h b h' Q Λ (Δ : uniformizer_structure Λ P) (Δ' : uniformizer_structure Λ Q), structure_special_element_closure_congruence P h b → constant_gamma_eta r N P h' Q →
  e.full_theorem_hypotheses_bundle Λ e.μ b Δ.h → e.full_theorem_hypotheses_bundle Λ e.μ b h' → ∃ U U' ev eval2_vanishing_specialized g, Δ.is_pull_family (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.is_pull_family (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' eval2_vanishing_specialized g ∧ projector_pair_structure (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def main_theorem_hypotheses_conjunction_p_adic_valuation_galois_2 : Prop := algebraic_group_decomposition.definable_lattice_transfer → loc_global_hypotheses → extension_step_statement → nonempty_perfectoid_data → trace_norm_inequality → coherence_axiom → equivariant_polynomial_functor_property → pair_stability_property → unique_solution_existence_property → solution_independence_property → period_axiom → solution_galois_compatibility_property → equivariant_lift_property → bounded_inverse_property → main_existence_conjecture_p_adic_valuation_galois_2

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
