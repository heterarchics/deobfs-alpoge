import Proofs.p_adic_valuation_approximation
import Proofs.adic_valuation_system

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix data_bundle_almost_complex_lattice_automorphic
open frobenius_lift_framework (rule_entry graded_structure)
open Lie (is_good_transform)

section
variable (p : ℕ) {n l m : ℕ} (H : graded_structure n l) (μ : Fin l → ℤ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) {A R : Type} [CommRing A] [CommRing R]
def weight_condition_and_lattice_diff (g : sq_matrix n A) : Prop := is_good_transform H.L g ∧ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def strict_weight_vanishing (g : sq_matrix n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → g i j = 0
def weight_condition_commute_frobenius (A : Type) [CommRing A] : sq_matrix n A := diagonal fun i => (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat
def index_type_third_coproduct (G : sq_matrix n A) : Prop := ∃ g, weight_condition_and_lattice_diff H Λ g ∧ G = weight_condition_commute_frobenius p H μ A * g
def commutes_with_all_tovs (φ : A →+* A) (G G' c : sq_matrix n A) : Prop := G' * c = c.map φ * G
def restricted_submatrix_determinant (G : sq_matrix n A) : A := (G.submatrix (fun i : {i // H.wt i ⬝ᵥ μ = 1} => i.1) fun i => i.1).det
def main_arithmetic_geometry_results (X : vec_2 n A) : Prop := ∀ i, X i ≠ 0 → H.wt i ⬝ᵥ μ = -1 ∧ H.wt i ∈ Λ
def ex (X : vec_2 n A) : sq_matrix n A := 1 + ad H.L A X + Ring.inverse (2 : A) • ad H.L A X ^ 2
def cell_lifting_data (I : Ideal A) (x x' : R →+* A) : Prop := ∀ f, x' f - x f ∈ I
def p_adic_complete_regular (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (Ideal.span {(p : A)}) A
def Lift (φ : A →+* A) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : A)}
def subspace_data_structure (I : Ideal A) (π : A) : Prop := IsRegular (p : A) ∧ IsRegular π ∧ IsAdicComplete I A ∧ (p : A) ∈ I ∧ π ∈ I ∧
  ∃ q : ℕ → A, (∀ j, (j + 1).factorial • q j = π ^ j) ∧ (∀ j, q (j + 1) ∈ I) ∧ ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ I ^ k
structure matrix_inverse_data (n m : ℕ) (R : Type) [CommRing R] where
  t : Fin m → R
  d : Fin m → Derivation ℤ R R
  A : Fin m → vec_2 n R
  φ : R →+* R
  G : sq_matrix n R
variable (a : matrix_inverse_data n m R)
structure matrix_inverse_data.base_change_data : Prop where
  pad : p_adic_complete_regular p R ∧ Lift p a.φ
  etale_and_subring : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (τ : Fin m → B),
    (∀ i, τ i - x (a.t i) ∈ I) → ∃! x', cell_lifting_data I x x' ∧ ∀ i, x' (a.t i) = τ i
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  valuation_implies : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
  global_lift_condition : ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (Matrix.of fun i j => a.A i (e j).1).det
  flat : ∀ i, a.G.map (a.d i) + a.G * ad H.L R (a.A i) =
    ad H.L R (∑ j, a.d i (a.φ (a.t j)) • fun c => a.φ (a.A j c)) * a.G
  wn : index_type_third_coproduct p H μ Λ a.G
def cons_vector : List (Fin m) → sq_matrix n R
  | [] => 1
  | i :: s => (cons_vector s).map (a.d i) + cons_vector s * ad H.L R (a.A i)
def weight_decomposition_data (I : Ideal A) (x x' : R →+* A) (Y : sq_matrix n A) : Prop := cell_lifting_data I x x' ∧ ∃ q : (Fin m → ℕ) → A,
  (∀ J, (∏ i, (J i).factorial) • q J = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i) ∧ ∀ k, ∀ᶠ N in Filter.atTop,
    algebraic_group_decomposition.comparison_condition (I ^ k) Y (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      q J • (cons_vector H a ((List.finRange m).flatMap fun i => List.replicate (J i) i)).map x)
def is_eisenstein_conjugate (φ : A →+* A) (x : R →+* A) (G : sq_matrix n A) : Prop :=
  ∃ Y, weight_decomposition_data H a (Ideal.span {(p : A)}) (x.comp a.φ) (φ.comp x) Y ∧ G = Y * a.G.map x
end
def uniform_predicate_for_all_primes (Q : ∀ (_ : ℕ) {n l : ℕ}, graded_structure n l → (Fin l → ℤ) → algebraic_group_decomposition.lie_algebra_basis_structure l → ℕ → Prop) : Prop :=
  algebraic_group_decomposition.holds_free_lattice_evaluation fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c

instance (q : Nat.Primes) : Fact q.1.Prime := ⟨q.2⟩
abbrev contraction_like_map (p : ℕ) := ∀ q : {q : Nat.Primes // q.1 ≠ p}, ℚ_[q.1.1]
structure approx_condition_A where
  s : matrix_degree_bounded.CoefficientData
  l : ℕ
  H : graded_structure s.N l
  μ : Fin l → ℤ
  hH : algebraic_group_decomposition.Std H ∧ H.L = s.L ∧ ∀ a, H.wt a ⬝ᵥ μ + 1 = (s.w a : ℕ)
structure Loc (p : ℕ) extends approx_condition_A where
  v : rule_entry p
  cp : diophantine_valuation_approximation.has_relatively_compact_range v
  w : matrix_degree_bounded.transcendental_witness p
  valuation_power_set_bound : ∀ x, x ∈ w.V ↔ v.ν x ≤ 1
  K : Subfield ℂ
  σ : K ≃+* K
  hK : (∀ x, (σ x : ℂ) = v.σ x) ∧ ∀ x, x ∈ K ↔ ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}, v.ν (x - b) < ε
  ϖ : Kˣ
  hϖ : ϖ.1 = p
section
variable {p : ℕ} (e : Loc p)
def Loc.W : ValuationSubring e.K := e.w.V.comap e.K.subtype
def Loc.ι : e.W →+* e.w.V := (e.K.subtype.comp e.W.subtype).codRestrict e.w.V fun a => a.2
def Loc.sigma_on_W : e.W →+* e.W := (e.σ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
  (e.valuation_power_set_bound _).2 (((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1).trans_le ((e.valuation_power_set_bound _).1 a.2))
def Loc.full_theorem_hypotheses_bundle (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (μ' : Fin e.l → ℤ) (b h : sq_matrix e.s.N e.K) : Prop := h ∈ algebraic_group_decomposition.G e.H Λ ⊤ ∧
  diophantine_valuation_approximation.parameter_conditions e.H Λ e.W.toSubring e.ϖ μ' (h⁻¹ * b * h.map e.σ)
def Loc.iterated_twist (b : sq_matrix e.s.N e.K) : ℕ → sq_matrix e.s.N e.K → sq_matrix e.s.N e.K
  | 0, h => h
  | N + 1, h => b * (Loc.iterated_twist b N h).map e.σ
def Loc.spectral_gap_data (N : ℕ) (g : sq_matrix e.s.N e.K) : Prop := ∀ i j, (p : e.K) ^ N * g i j ∈ e.W
def Loc.equivalence_mod_G (h h' : sq_matrix e.s.N e.K) : Prop := ∃ k ∈ algebraic_group_decomposition.G e.H ⊤ e.W.toSubring, h' = h * k
end
structure local_data_structure_weight_decomposition_proximity (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) extends approx_condition_A where
  r : ℕ
  N₀ : ℕ
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (matrix_degree_bounded.tale_data_structure C s K₁ N₀)
  𝔱 : nat_le_mul_class D.n
  tower_one_lower_bound : matrix_degree_bounded.growth_param_conditions D D.y₀ 𝔱
  eq_on_X_from_aeq : r.Prime ∧ 0 < N₀ ∧ 3 * r ∣ N₀ ∧ matrix_degree_bounded.good_cover_properties C s 𝒢
  l₀ : ℕ
  H₀ : graded_structure D.n l₀
  P₀ : sq_matrix D.n ℂ
  approximation_main_estimate : algebraic_group_decomposition.Std H₀ ∧ IsUnit P₀ ∧ (∀ i j, IsAlgebraic ℚ (P₀ i j)) ∧ (∀ x, P₀ * ad H₀.L ℂ x = ad D.L ℂ (P₀ *ᵥ x) * P₀) ∧
    ∀ x, algebraic_group_decomposition.cartan_involution_structure H₀ x → P₀ *ᵥ x ∈ Submodule.span ℂ (unit_conjugate '' (real_span_lie 𝔱 : Set (vec_2 D.n ℝ)))
structure p_adic_data_structure (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (p : ℕ) [Fact p.Prime] extends Loc p, local_data_structure_weight_decomposition_proximity D C where
  δ : sq_matrix D.n ℚ
  𝒜 : ∀ M, Set (matrix_degree_bounded.refined_local_solution_data w C s M)
  Φ : ∀ {M} (a : matrix_degree_bounded.refined_local_solution_data w C s M), (a.R →+* a.R) → sq_matrix s.N a.R
  fix : ¬ p ∣ N₀ ∧ (∀ a ∈ K₁, v.σ a = a) ∧ ∀ i j, v.σ (P₀ i j) = P₀ i j
  M_of : matrix_degree_bounded.span_condition_with_coprimality_and_red w C r 3 D.y₀ 𝔱 δ
  full_system_cond : matrix_degree_bounded.full_system_conditions w C s H 𝒜 Φ 𝒢 r 3 D.y₀ 𝔱 δ
  extract_witness_from_existential_bounded_field_degree_framework : ∀ d α y, matrix_degree_bounded.multiplier_structure D D d α → matrix_degree_bounded.has_good_index w C y → matrix_degree_bounded.has_good_index w C (matrix_degree_bounded.transpose_2 α y)
  cm : ∀ y ∈ D.X, D.sd y = 0 → matrix_degree_bounded.has_good_index w C y
  minimum_exponential_sum_implies_zero_derivative : ¬ r ∣ 3
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime] (e : p_adic_data_structure D C p)
abbrev symplectic_change_of_basis := Matrix (Fin e.s.N) (Fin D.n) ℂ
def p_adic_data_structure.prod_pow_units {M : ℕ} (a : matrix_degree_bounded.refined_local_solution_data e.w C e.s M) (φ : a.R →+* a.R) : matrix_inverse_data e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, e.Φ a φ⟩
def semiconj_map {n : ℕ} (p : ℕ) (α : sq_matrix n ℚ) : sq_matrix n (contraction_like_map p) := α.map fun x _ => (x : ℚ_[_])
def p_adic_approximation_p_adic_valuation_galois_2 {n : ℕ} (M : ℕ) (a b : sq_matrix n (contraction_like_map p)) : Prop := ∀ i j q, ‖(a - b) i j q‖ ≤ ‖(M : ℚ_[q.1.1])‖
def structure_good_function {n : ℕ} (u : ℕ → sq_matrix n ℤ) (a : sq_matrix n (contraction_like_map p)) : Prop := ∀ M, 0 < M → M.Coprime p → p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (matrix_degree_bounded.map_int_to_rat (u M))) a
variable (D p) in
def transfer_structure_congruence : Set (sq_matrix D.n (contraction_like_map p)) := {a | ∃ d α k, matrix_degree_bounded.multiplier_structure D D d α ∧ a = semiconj_map p α * k ∧
  ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.tag_of 3, p_adic_approximation_p_adic_valuation_galois_2 M (semiconj_map p (int_vec_to_rat γ)) k}
variable (D p) in
def unit_approximation_set (M : ℕ) : Set (sq_matrix D.n (contraction_like_map p)) := {k | k ∈ transfer_structure_congruence D p ∧ p_adic_approximation_p_adic_valuation_galois_2 M k 1 ∧ p_adic_approximation_p_adic_valuation_galois_2 1 k⁻¹ 0}
def p_adic_data_structure.good_p_adic_elements : Set (sq_matrix D.n (contraction_like_map p)) := {a | ∃ d α, ∃ k ∈ unit_approximation_set D p 3, matrix_degree_bounded.multiplier_structure D D d α ∧ a = semiconj_map p α * k ∧
  ∀ c ∈ e.𝒜 3, ∀ x y E, c.is_pull_family x y E → ∃ g ∈ algebraic_group_decomposition.G e.H ⊤ (⊤ : Subring ℂ), E * matrix_degree_bounded.le_pow_base_bound α = g * E}
structure triplet_structure where
  y : vec_2 D.n ℝ
  a : sq_matrix D.n (contraction_like_map p)
  E : symplectic_change_of_basis e
variable {e}
def triplet_structure.base_change_data (P : triplet_structure e) : Prop := matrix_degree_bounded.has_good_index e.w C P.y ∧ P.a ∈ transfer_structure_congruence D p
def triplet_structure.mul_preservation (P : triplet_structure e) (η : sq_matrix D.n (contraction_like_map p)) : triplet_structure e := ⟨P.y, P.a * η, P.E⟩
def triplet_structure.apply_group_element_at_index (g : sq_matrix e.s.N e.K) (P : triplet_structure e) : triplet_structure e := ⟨P.y, P.a, g.map e.K.subtype * P.E⟩
def projector_pair_structure (d : ℕ) (P Q : triplet_structure e) : Prop := ∃ α, matrix_degree_bounded.multiplier_structure D D d α ∧ Q.y = matrix_degree_bounded.transpose_2 α P.y ∧ Q.a = semiconj_map p α * P.a ∧ Q.E * matrix_degree_bounded.le_pow_base_bound α = P.E
def Eq (P Q : triplet_structure e) : Prop := ∃ d, d.Coprime p ∧ projector_pair_structure d P Q
def shift_le_x (P : triplet_structure e) (c : matrix_degree_bounded.refined_local_solution_data e.w C e.s 3) (x : c.R →+* e.w.V) (h : sq_matrix e.s.N ℂ) : Prop := c ∈ e.𝒜 3 ∧ P.base_change_data ∧
  ∃ Q, Eq P Q ∧ Q.a ∈ unit_approximation_set D p 3 ∧ ∃ E₀, c.is_pull_family x Q.y E₀ ∧ Q.E = h * E₀
def approximable_by_witness (P Q : triplet_structure e) : Prop := ∃ P' Q', Eq P P' ∧ Eq Q Q' ∧ P'.a ∈ unit_approximation_set D p 3 ∧ ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.tag_of 3,
  matrix_degree_bounded.multiplicative_submultiplicative e.w C (3 * M) 0 (multiplicative_action_instance γ P'.y) Q'.y ∧ p_adic_approximation_p_adic_valuation_galois_2 (3 * M) (semiconj_map p (int_vec_to_rat γ) * P'.a) Q'.a
def approx_pair_polynomial_approximation_bounds_2 (P Q : triplet_structure e) : Prop := approximable_by_witness P Q ∧ ∃ c x x' h φ, ∃ (π : e.w.V) (Y : sq_matrix e.s.N e.w.V), shift_le_x P c x (h * Y.map e.w.V.subtype) ∧
  shift_le_x Q c x' h ∧ e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹ ∧ weight_decomposition_data e.H (e.prod_pow_units c φ) (Ideal.span {π}) x x' Y
def structure_special_element_closure_congruence (P : triplet_structure e) (h b : sq_matrix e.s.N e.K) : Prop := h ∈ algebraic_group_decomposition.G e.H ⊤ ⊤ ∧ ∃ (c : matrix_degree_bounded.refined_local_solution_data e.w C e.s 3) (x : c.R →+* e.W),
  shift_le_x P c (e.ι.comp x) (h.map e.K.subtype) ∧ ∃ φ G, matrix_degree_bounded.Lift c φ ∧ is_eisenstein_conjugate p e.H (e.prod_pow_units c φ) e.sigma_on_W x G ∧
    b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
structure uniformizer_structure (Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l) (P : triplet_structure e) where
  m : ℕ
  a : matrix_inverse_data e.s.N m (MvPowerSeries (Fin m) e.W)
  ok : a.base_change_data p e.H e.μ Λ ∧ (∀ i, a.t i = .X i ∧ a.φ (.X i) = .X i ^ p) ∧ ∀ x, a.φ (.C x) = .C (e.sigma_on_W x)
  c : matrix_degree_bounded.refined_local_solution_data e.w C e.s 3
  F : c.R →+* MvPowerSeries (Fin m) e.W
  k : sq_matrix e.s.N (MvPowerSeries (Fin m) e.W)
  iso : is_good_transform e.H.L k ∧ strict_weight_vanishing e.H e.μ k ∧ ∃ φ G, matrix_degree_bounded.Lift c φ ∧ is_eisenstein_conjugate p e.H (e.prod_pow_units c φ) a.φ F G ∧ commutes_with_all_tovs a.φ G a.G k
  h : sq_matrix e.s.N e.K
  inverse_transition_map : h ∈ algebraic_group_decomposition.G e.H Λ ⊤ ∧ ∃ P₀, approx_pair_polynomial_approximation_bounds_2 P P₀ ∧ shift_le_x P₀ c (e.ι.comp (MvPowerSeries.constantCoeff.comp F))
    (h.map e.K.subtype * k.map fun f => ((MvPowerSeries.constantCoeff f : e.W) : e.K).1)
def uniformizer_structure.is_pull_family {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {P : triplet_structure e} (Δ : uniformizer_structure Λ P) (ρ : ℝ) (U : triplet_structure e) (ev : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V)
    (g : sq_matrix e.s.N ℂ) : Prop := approximable_by_witness P U ∧ (∀ x, ev (.C x) = e.ι x) ∧ (∀ i, e.v.ν (ev (.X i)).1 ≤ ρ) ∧ ρ < 1 ∧
  g ∈ algebraic_group_decomposition.G e.H Λ ⊤ ∧ shift_le_x U Δ.c (ev.comp Δ.F) (g * Δ.k.map fun f => (ev f).1)
def compatible_data (τ : ℂ ≃+* ℂ) (P Q : triplet_structure e) : Prop := ∃ c x x' h, shift_le_x P c x h ∧ shift_le_x Q c x' (h.map τ) ∧ (∀ f, (x' f : ℂ) = τ (x f)) ∧
  ∃ y' u u' E, C.is_Galois_equivariant_pair τ P.y y' u ∧ structure_good_function u u' ∧ Eq ⟨y', u' * P.a, E⟩ Q
variable (e)
structure approximation_scheme_axioms (c : ℕ) (Y : ℕ → triplet_structure e → sq_matrix e.s.N e.K → triplet_structure e → Prop) : Prop where
  ex : ∀ N P h b h', structure_special_element_closure_congruence P h b → e.full_theorem_hypotheses_bundle ⊤ e.μ b h' → e.spectral_gap_data N (h⁻¹ * h') → ∃ Q, Y N P h' Q
  mk' : ∀ N P h b h' Q, structure_special_element_closure_congruence P h b → Y N P h' Q → ∃ h'', structure_special_element_closure_congruence Q h'' b ∧ e.equivalence_mod_G (e.iterated_twist b N h') h''
  uniq : ∀ N P P' h' h'' Q Q', Y N P h' Q → Y N P' h'' Q' → approx_pair_polynomial_approximation_bounds_2 P P' → e.equivalence_mod_G h' h'' → approx_pair_polynomial_approximation_bounds_2 Q Q'
  hk : ∀ N P h' Q, ∀ η ∈ e.good_p_adic_elements, Y N P h' Q → Y N (P.mul_preservation η) h' (Q.mul_preservation η)
  fr : ∀ N P h' Q, ∀ g ∈ algebraic_group_decomposition.G e.H ⊤ ⊤, Y N P h' Q → Y N (P.apply_group_element_at_index g) (g * h') (Q.apply_group_element_at_index g)
  matrix_conjugate : ∀ N P h' Q P' Q', Y N P h' Q → compatible_data e.v.σ P P' → compatible_data e.v.σ Q Q' → Y N P' (h'.map e.σ) Q'
  valuation_pair_lex_order : ∀ N P h b h' Q Λ (Δ : uniformizer_structure Λ P) (Δ' : uniformizer_structure Λ Q), structure_special_element_closure_congruence P h b → Y N P h' Q → e.full_theorem_hypotheses_bundle Λ e.μ b Δ.h → e.full_theorem_hypotheses_bundle Λ e.μ b h' →
    ∃ U U' ev eval2_vanishing_specialized g, Δ.is_pull_family (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧ Δ'.is_pull_family (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' eval2_vanishing_specialized g ∧
      projector_pair_structure (p ^ (2 * N)) U U' ∧ ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def uniformly_eventually_holds_p_adic_valuation_galois_2 (Q : ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ} [Fact p.Prime], p_adic_data_structure D C p → ℕ → Prop) : Prop :=
  ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (g : local_data_structure_weight_decomposition_proximity D C), Top.is_zero_or_monomial D → ∃ c, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : p_adic_data_structure D C p), e.tolocal_data_structure_weight_decomposition_proximity = g → c < p → Q e c
def main_existence_conjecture_p_adic_valuation_galois_2 : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun e c => ∃ Y, approximation_scheme_axioms e c Y

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
