module
public import Proofs.witt_verschiebung_filtration
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.bounded_pole_structure
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def witt_coefficient_filter_condition {S : Type} [CommRing S] (Φ : step_function_structure_entropy_decomposition_determinant S) (α : ℕ) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def witt_filtration_transfer_statement : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : step_function_structure_entropy_decomposition_determinant S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : step_function_structure_entropy_decomposition_determinant (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ witt_coefficient_filter_condition p Φ α γ m a) ∧
  (∀ γ a, coeff_in_filter_scaled Φ γ m a → witt_coefficient_filter_condition p Φ α γ m a ∧ (a.coeff 0 = 0 → witt_coefficient_filter_condition p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, witt_coefficient_filter_condition p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def multivariate_polynomial_filtration_bound : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ] (c : Λ →+* W)
  (Ψ : step_function_structure_entropy_decomposition_determinant W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def coeff_recursion_formula : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ] [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
    (eval₂ c (fun i => structure_sigma_decomposition_and_lattice.alg_ev_map j (a i)) P).coeff (j + 1)

def implies_coefficient_recursion : Prop := multivariate_polynomial_filtration_bound → coeff_recursion_formula p

def degree_weight_function_witt_verschiebung_filtration {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def filtration_graded_exponent {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + ∑ i, (degree_weight_function_witt_verschiebung_filtration g i₀ i : ℤ) * Finsupp.weight (weight_exponent p i) b

def graded_coefficient_membership {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ)
    (Q : mv_poly_ring_witt_verschiebung_filtration R s m) : Prop :=
  ∀ b, (filtration_graded_exponent p g α i₀ x b < 0 → Q.coeff b = 0) ∧ Q.coeff b ∈ Φ.F (filtration_graded_exponent p g α i₀ x b).toNat

def graded_filtration_existence : Prop := ∀ (s H m g α : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (i₀ : Fin s),
  ∃ Ψ : step_function_structure_entropy_decomposition_determinant (mv_poly_ring_witt_verschiebung_filtration R s m), Monotone Ψ.F ∧ (∀ x Q, Q ∈ Ψ.F x ↔ graded_coefficient_membership p K Φ g α i₀ x Q) ∧
    (∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D) ∧
    ∀ v : Fin s × Fin m, X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - degree_weight_function_witt_verschiebung_filtration g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))

def witt_vector_frobenius : Prop := ∀ (s g H m : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (y : R)
  (ξ : Fin s → R) (E : implicit_function_data_witt_verschiebung_filtration p K Φ g y ξ), 0 < g → ∃ η : Fin m → mv_poly_ring_witt_verschiebung_filtration R s m,
    (∀ α ≥ 8 * g, ∀ j : Fin m, graded_coefficient_membership p K Φ g α E.i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (E.M' ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
      (∀ j ≤ m, (eval_witt_poly p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j)

def witt_vector_filtration : Prop := witt_filtration_transfer_statement p → multivariate_polynomial_filtration_bound → coeff_recursion_formula p → graded_filtration_existence p K → witt_vector_frobenius p K

def bounded_weight_condition_witt_verschiebung_filtration {s m : ℕ} (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (weight_exponent p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀ ∧ w₀ ≤ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b + y * p ^ m

def up_succ_decomposition_operator_norm_indicator_properties {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (M' : R) (N : ℕ)
    (Q : mv_poly_ring_witt_verschiebung_filtration R s m) : mv_poly_ring_witt_verschiebung_filtration R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

def twisted_evaluation_filtration_bound : Prop := ∀ (s H m g l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)
  (i₀ : Fin s) (M M' : R) (η : Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (Q : mv_poly_ring_witt_verschiebung_filtration R s m), M * M' = 1 → M ∈ Φ.F g → M' ∈ Φ.F g →
  (∀ α ≥ 8 * g, ∀ j : Fin m, graded_coefficient_membership p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
    (C (M' ^ p ^ ((j : ℕ) + 1)) * η j)) →
  (∀ b ∈ Q.support, bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b) → (∀ b, Q.coeff b ∈ Φ.F D) →
  mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w₀ (up_succ_decomposition_operator_norm_indicator_properties i₀ η M' (l * p ^ m) Q) ∧
    ∀ y ≥ c, ∀ b, bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b → (up_succ_decomposition_operator_norm_indicator_properties i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.F (D + 25 * g * s * y * p ^ m)

def main_implication_prop_witt_verschiebung_filtration : Prop := graded_filtration_existence p K → twisted_evaluation_filtration_bound p K

def scaled_aeval_transform {R : Type} [CommRing R] {s m : ℕ} (ξ index_map_x : Fin s → R) (N : ℕ) (Q : mv_poly_ring_witt_verschiebung_filtration R s m) : mv_poly_ring_witt_verschiebung_filtration R s m :=
  C ((∏ i, index_map_x i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

def transformed_poly_properties : Prop := ∀ (s H m l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H)
  (ξ index_map_x : Fin s → R) (Q : mv_poly_ring_witt_verschiebung_filtration R s m),
  (∀ i, ξ i * index_map_x i = 1 ∧ ξ i ∈ Φ.F 1 ∧ index_map_x i ∈ Φ.F 1) → (∀ b ∈ Q.support, bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b) →
  (∀ b, Q.coeff b ∈ Φ.F D) →
  mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) w₀ (scaled_aeval_transform p ξ index_map_x (l * p ^ m) Q) ∧
    (∀ b, (scaled_aeval_transform p ξ index_map_x (l * p ^ m) Q).coeff b ∈ Φ.F (D + s * c * p ^ m)) ∧
    ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
      f (∏ i, ξ i) ^ (l * p ^ m) *
        eval₂ f (fun v => x v * f (index_map_x v.1) ^ p ^ ((v.2 : ℕ) + 1)) (scaled_aeval_transform p ξ index_map_x (l * p ^ m) Q)

def variable_substitution_properties : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : mv_poly_ring_witt_verschiebung_filtration R s m),
  (∀ N, mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) N Q → mv_polynomial_weight_bounded (degree_weight_witt_verschiebung_filtration p) N (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A), eval₂ f v' (frobenius_like_endomorphism_witt_verschiebung_filtration_2 p R m e i₀ Q) =
    eval₂ f (fun v => ((one_point_coords p 1 (fun j => v' (i₀, j)) ^ (e v.1 % (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else one_point_coords p 1 fun j => v' (v.1, j)) : WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def weighted_ennreal_sum {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b else 0

def convergent_weighted_sum_exists : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def tail_weight_bound : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) ≤
      4 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def weighted_sum_bounds : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (weight_exponent p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def combined_convergence_bounds : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (weight_exponent p i) b) ≤
      4 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * weighted_ennreal_sum p (m := 2 ^ l) x (fun b => Finsupp.weight (weight_exponent p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * weighted_ennreal_sum p (s := s) (m := 2 ^ l) x (fun _ => True)

def counting_inequality_witt_verschiebung_filtration : Prop := ∀ (s g n₀ l c' : ℕ), 0 < s → 0 < g → 0 < n₀ → 2 * 2 ^ l ≤ p →
  100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l y w₀ b ∧ ¬ bounded_weight_condition_witt_verschiebung_filtration p l (y - 1) w₀ b}.ncard *
        (52 * g * s ^ 2 * y * p ^ m) ^ s) +
      ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (degree_weight_witt_verschiebung_filtration p) b ≤ w₀ ∧
        (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (weight_exponent p i₀) b}.ncard * (52 * g * s ^ 2 * c * p ^ m) ^ s) <
    {b : Fin s × Fin m →₀ ℕ | bounded_weight_condition_witt_verschiebung_filtration p l c w₀ b}.ncard * (p ^ m + 1) ^ s

def bounds_imply_counting : Prop := combined_convergence_bounds p → counting_inequality_witt_verschiebung_filtration p

def filtered_module_nonzero_element : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R), (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

def tree_recursive_polynomial {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ} {Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H} {B : Type}
    [DecidableEq B] (𝒯 : tree_data_witt_verschiebung_filtration_2 p K Φ g B) (η : B → Fin m → mv_poly_ring_witt_verschiebung_filtration R s m) (N : ℕ) (Q₀ : mv_poly_ring_witt_verschiebung_filtration R s m) :
    ℕ → B → mv_poly_ring_witt_verschiebung_filtration R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      up_succ_decomposition_operator_norm_indicator_properties (𝒯.pos β) (η β) (𝒯.E β h).M' N (tree_recursive_polynomial 𝒯 η N Q₀ n (𝒯.par β))

def tree_evaluation_identity : Prop := ∀ (s g H m N : ℕ) (B R : Type) [DecidableEq B] [CommRing R] [Algebra K R]
  (Φ : filtered_ring_structure_witt_verschiebung_filtration K R s H) (𝒯 : tree_data_witt_verschiebung_filtration_2 p K Φ g B) (η : B → Fin m → mv_poly_ring_witt_verschiebung_filtration R s m),
  (∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
      (x : Fin s → WittVector p A), Y.coeff 0 = f (𝒯.ξ (𝒯.par β) (𝒯.pos β)) → (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (eval_witt_poly p K (fun o : Option (Fin s) => o.elim Y x) (𝒯.E β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j)) →
  ∀ (Q₀ : mv_poly_ring_witt_verschiebung_filtration R s m) (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.tree_truncation_data p K m A) (β : B),
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (tree_recursive_polynomial p K 𝒯 η N Q₀ (𝒯.rk β) β)

def main_theorem_hypotheses_witt_verschiebung_filtration : Prop := witt_vector_frobenius p K → twisted_evaluation_filtration_bound p K → transformed_poly_properties p K → variable_substitution_properties p K →
  counting_inequality_witt_verschiebung_filtration p → filtered_module_nonzero_element K → tree_evaluation_identity p K → witt_vector_weighted_frobenius p K

end bounded_height_framework.height_bound_implications.bounded_pole_structure
