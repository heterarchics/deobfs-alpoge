import Proofs.bounded_poly_conjugation_size
import Proofs.vanishing_set_bounds
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights
open Module Filter Matrix
open Fintype (card)
abbrev Q := AlgebraicClosure ℚ
abbrev irreducible_bounded_degree := IntermediateField ℚ Q
abbrev galois_representation_structure_sigma_decomposition_and_lattice := AbsoluteValue Q ℝ
def iterated_power_tower_bounded_height_finiteness (k R : ℕ) : ℕ := (2 ^ ·)^[20 * k] (R + 65536)
section feasible_set_def
variable {ι κ T D : Type}
def ht [Finite ι] (x : ι → Q) : ℝ :=
  sSup {r | ∃ (F : irreducible_bounded_degree) (_ : NumberField F) (y : ι → F), x = (fun i => (y i : Q)) ∧ r = Height.logHeight y / finrank ℚ F}
def one_2 (x : ι → Q) : Option ι → Q := fun o => o.elim 1 x
def sieve_parameter_conditions (x y : ι → Q) : Prop := ∃ c : Q, c ≠ 0 ∧ x = c • y
def closure_under_ops_analytic_closure_operations (k : irreducible_bounded_degree) (x : ι → Q) : Prop := ∀ i, x i ∈ k
def CompatibleResidueMapClass (k : irreducible_bounded_degree) (x : ι → Q) : Prop := ∃ y, closure_under_ops_analytic_closure_operations k y ∧ sieve_parameter_conditions x y
def valuation_subring_not_mem_iff (v : galois_representation_structure_sigma_decomposition_and_lattice) (x : ι → Q) : ℝ := ⨆ i, v (x i)
open Classical in
def wt (v : galois_representation_structure_sigma_decomposition_and_lattice) (C : ℕ) : ℝ := if IsNonarchimedean v then 1 else C
def to_function (x : ι → Q) (y : κ → Q) : ι × κ → Q := fun p => x p.1 * y p.2
def product_powers (e : ℕ) (x : ι → Q) : (Fin e → ι) → Q := fun w => ∏ s, x (w s)
abbrev tangent_space_structure (e : ℕ) (ι : Type) := (Fin e → ι) → Q
abbrev arithmetic_geometry_heights (ι : Type) := Matrix (ι × ι) ((Fin 2 → ι) × (Fin 2 → ι)) Q
variable [Fintype ι] [Fintype κ] [AddCommGroup T] [AddCommGroup D]
def ad_equiv_t_scalar_action (L : arithmetic_geometry_heights ι) (x y : ι → Q) : ι × ι → Q := L *ᵥ to_function (product_powers 2 x) (product_powers 2 y)
structure additive_characteroid_structure (x : T → ι → Q) (L : arithmetic_geometry_heights ι) : Prop where
  ne : ∀ a, x a ≠ 0
  add : ∀ a b, sieve_parameter_conditions (ad_equiv_t_scalar_action L (x a) (x b)) (to_function (x (a + b)) (x (a - b)))
def compatible_shift_sequences (ξ : D → ι → Q) (L : arithmetic_geometry_heights ι) : Prop := ∀ a b, ad_equiv_t_scalar_action L (ξ a) (ξ b) = to_function (ξ (a + b)) (ξ (a - b))
omit [AddCommGroup T] in
def epsilon_closure (x : T → ι → Q) (S : Set T) : Set T := {b | ∀ e (p : tangent_space_structure e ι), (∀ a ∈ S, p ⬝ᵥ product_powers e (x a) = 0) → p ⬝ᵥ product_powers e (x b) = 0}
def galois_setting (S : Set T) (n : ℕ) : Set T := {a | ∃ l : List T, l.length ≤ n ∧ (∀ b ∈ l, b ∈ S ∨ -b ∈ S) ∧ l.sum = a}
def quadratic_limit_function (h : T → ℝ) (a : T) : ℝ := limUnder atTop fun n : ℕ => h (n • a) / n ^ 2
def quadratic_form_property (q : T → ℝ) : Prop := (∀ a, 0 ≤ q a) ∧ ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b
def gowers_sphere_energy_bounds (h : T → ℝ) : Prop := (∀ a, Tendsto (fun n : ℕ => h (n • a) / n ^ 2) atTop (nhds (quadratic_limit_function h a))) ∧ quadratic_form_property (quadratic_limit_function h)
omit [AddCommGroup D] in
def poly_ring_galois_valuation_descent (ξ : D → ι → Q) (H : ℝ) : Prop := ∀ n (a : Fin n → D), ht (fun p : Fin n × ι => ξ (a p.1) p.2) ≤ H
omit [AddCommGroup T] [Fintype ι] in
def divisibility_at_point (x : T → ι → Q) (P : MvPolynomial ι Q) : Prop := ∀ a (c : Q), P.eval (c • x a) = 0
omit [AddCommGroup T] [Fintype ι] in
structure hermitian_complex_structure (x : T → ι → Q) : Prop where
  join_adjoin_refinement : ∀ P P', divisibility_at_point x (P * P') → divisibility_at_point x P ∨ divisibility_at_point x P'
  lin : ∀ P, divisibility_at_point x P → P.IsHomogeneous 1 → P = 0
  nilpotent_ideal_membership : ∀ P P' n (c : Fin n → MvPolynomial ι Q), ¬ divisibility_at_point x P' → (∀ i, (c i).IsHomogeneous (n - i)) →
    divisibility_at_point x (P ^ n + ∑ i, c i * P ^ i.1 * P' ^ (n - i)) → ∃ L, L.IsHomogeneous 1 ∧ divisibility_at_point x (P - L * P')
omit [AddCommGroup T] in
def main_sieve_estimate (β : ℕ) (x : T → ι → Q) : Prop :=
  ∀ y ≠ 0, (∀ p : tangent_space_structure β ι, (∀ a, p ⬝ᵥ product_powers β (x a) = 0) → p ⬝ᵥ product_powers β y = 0) → ∃ a, sieve_parameter_conditions y (x a)
structure complex_analytic_structure (k : irreducible_bounded_degree) (R : ℕ) (ξ : D → ι → Q) : Prop where
  exact : ∃ L, compatible_shift_sequences ξ L
  fin : ∀ a, (Set.range fun n : ℕ => ξ (n • a)).Finite
  implies_4 : ∀ (s : Q ≃ₐ[k] Q) (a b : D), ∃ U : D →+ D, ∀ m n : ℤ, s ∘ ξ (m • a + n • b) = ξ (U (m • a + n • b))
  explicit_5x5_matrix : ∃ (o : ι) (n : ℕ) (t : Fin n → D), 0 < n ∧ n ≤ R ∧ (∀ a i, ∃ a' ζ, IsOfFinOrder ζ ∧ ξ a i = ζ * ξ a' o) ∧
    ∀ a, ∃ ζ : Fin n → Q, (∀ j, IsOfFinOrder (ζ j)) ∧ ∑ j, ζ j * ξ (a + t j) o = n * ξ a o ∧
      ∀ i ≠ o, ∑ j, ζ j * ξ (a + t j) i = 0
structure height_bound_setup (k : irreducible_bounded_degree) (R β : ℕ) (x : T → ι → Q) (ξ : D → ι → Q) (τ : D →+ T) : Prop where
  fd : FiniteDimensional ℚ k
  le : card ι + β + 5 ≤ R ∧ 0 < β ∧ 2 ≤ card ι
  inj : ∀ a b, sieve_parameter_conditions (x a) (x b) → a = b
  par : ∀ a, sieve_parameter_conditions (ξ a) (x (τ a))
  dense : ∀ b, b ∈ epsilon_closure x (Set.range τ)
  ext : ∀ L, compatible_shift_sequences ξ L → additive_characteroid_structure x L
  cut : main_sieve_estimate β x
  map_aeval_2 : hermitian_complex_structure x
  tor : complex_analytic_structure k R ξ
structure bezout_coprime_data (k : irreducible_bounded_degree) {β : ℕ} (x : T → ι → Q) (ξ : D → ι → Q) (L : arithmetic_geometry_heights ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q) : Prop where
  closure_under_ops_3 : ∀ i, closure_under_ops_analytic_closure_operations k (L i)
  closure_under_ops_2 : ∀ i, closure_under_ops_analytic_closure_operations k (G i)
  exact : ∃ c ∈ k, compatible_shift_sequences ξ (c • L)
  box_set : additive_characteroid_structure x L
  cut : ∀ y ≠ 0, G *ᵥ product_powers β y = 0 ↔ ∃ a, sieve_parameter_conditions y (x a)
omit [Fintype ι] [Fintype κ] in
def co {α α' : Type} (F : Matrix ι α Q) (G : Matrix κ α' Q) : Option ((ι × α) ⊕ (κ × α')) → Q :=
  one_2 (Sum.elim (fun p => F p.1 p.2) fun p => G p.1 p.2)
def galois_descent_data_galois_descent_framework (β : ℕ) (ξ : D → ι → Q) (H : ℝ) : Prop := ∃ (u : (ι → Q) ≃ₗ[Q] ι → Q) (r : ℕ) (F : Matrix ι (Fin 4 → ι) Q)
  (G : Matrix (Fin r) (Fin β → ι) Q), ht (co F G) ≤ H ∧ (∀ y, G *ᵥ product_powers β y = 0 → F *ᵥ product_powers 4 y = 0 → y = 0) ∧
    ∀ a, G *ᵥ product_powers β (u (ξ a)) = 0 ∧ F *ᵥ product_powers 4 (u (ξ a)) = u (ξ (2 • a))
omit [AddCommGroup T] in
def good_basis_data (v : galois_representation_structure_sigma_decomposition_and_lattice) (x : T → ι → Q) (L : arithmetic_geometry_heights ι) : Prop :=
  (∀ i j, v (L i j) ≤ 1) ∧ ∀ a, valuation_subring_not_mem_iff v (x a) ^ 4 ≤ valuation_subring_not_mem_iff v (ad_equiv_t_scalar_action L (x a) (x a))
omit [Fintype ι] in
def approx_mod_integer (v : galois_representation_structure_sigma_decomposition_and_lattice) (x y : ι → Q) : Prop := ∀ i j, v (x i * y j - x j * y i) < valuation_subring_not_mem_iff v x * valuation_subring_not_mem_iff v y
def exists_nonvanishing_homogeneous (H : ℝ) (P : galois_representation_structure_sigma_decomposition_and_lattice → Prop) : Prop := ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : galois_representation_structure_sigma_decomposition_and_lattice, IsNonarchimedean v → v N = 1 → P v
def quadratic_form_entry {r : ℕ} (q : T → ℝ) (P : Fin r → T) : ℝ := (of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2).det
end feasible_set_def
def induction_on_setup (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], irreducible_bounded_degree → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) → Prop) :
    Prop := ∀ (ι T D : Type) [Fintype ι] [AddCommGroup T] [AddCommGroup D] k R β (x : T → ι → Q) (ξ : D → ι → Q) τ,
  height_bound_setup k R β x ξ τ → P k R β x ξ

def growack_function_properties : Prop := (∀ k k' R R', k ≤ k' → R ≤ R' → iterated_power_tower_bounded_height_finiteness k R ≤ iterated_power_tower_bounded_height_finiteness k' R') ∧ (∀ k R, R + 65536 ≤ iterated_power_tower_bounded_height_finiteness k R) ∧
  (∀ k R x, x ≤ iterated_power_tower_bounded_height_finiteness k R → (x ^ x ^ x ^ x ^ x).factorial ≤ iterated_power_tower_bounded_height_finiteness (k + 1) R) ∧ (∀ k k' R, iterated_power_tower_bounded_height_finiteness k (iterated_power_tower_bounded_height_finiteness k' R) ≤ iterated_power_tower_bounded_height_finiteness (k + k' + 1) R) ∧
  (∀ k ≤ 99, ∀ R, 0 < R → iterated_power_tower_bounded_height_finiteness k R ≤ ack 5 R) ∧ ∀ j R, 5 ≤ j → 2 ≤ R → ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) ∧
    iterated_power_tower_bounded_height_finiteness 9 (ack j (iterated_power_tower_bounded_height_finiteness 9 R)) ≤ ack (j + 1) R
def height_logheight_formula : Prop := ∀ (ι F : Type) [Finite ι] [Field F] [NumberField F] (i : F →+* Q) (y : ι → F),
  ht (i ∘ y) = Height.logHeight y / finrank ℚ F
def tensor_extension_with_matrix_compatibility : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (x : ι → Q) (y : κ → Q), 0 ≤ ht x ∧ (∀ x', sieve_parameter_conditions x x' → ht x = ht x') ∧
  (∀ s : Q →+* Q, ht (s ∘ x) = ht x) ∧ (x ≠ 0 → y ≠ 0 → ht (to_function x y) = ht x + ht y) ∧ (∀ e, ht (product_powers e x) = e * ht x) ∧
  ((∀ j, y j = 0 ∨ ∃ i ζ, IsOfFinOrder ζ ∧ y j = ζ * x i) → ht y ≤ ht x) ∧ ht (one_2 (Sum.elim x y)) ≤ ht (one_2 x) + ht (one_2 y) ∧
  ∀ a : Matrix κ ι Q, ht (a *ᵥ x) ≤ ht (fun p : κ × ι => a p.1 p.2) + ht x + Real.log (card ι)
def height_inequality_from_valuation_bound_theta_abelian_variety_heights : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (x : ι → Q) (y : κ → Q) (z : μ → Q) (Δ : Q) (a b C : ℕ),
  Δ ≠ 0 → y ≠ 0 → z ≠ 0 → 0 < C → (∀ v : galois_representation_structure_sigma_decomposition_and_lattice, v Δ * valuation_subring_not_mem_iff v x ^ a ≤ wt v C * valuation_subring_not_mem_iff v y ^ b * valuation_subring_not_mem_iff v z) → a * ht x ≤ Real.log C + b * ht y + ht z
def not_implies_x : Prop := ∀ (ι : Type) [Fintype ι] (k : irreducible_bounded_degree) (x : ι → Q), FiniteDimensional ℚ k → closure_under_ops_analytic_closure_operations k x →
  exists_nonvanishing_homogeneous (finrank ℚ k * ht (one_2 x)) fun v => ∀ i, v (x i) ≤ 1
def nullstellensatz_degree_bound_theta_abelian_variety_heights : Prop := ∀ (ι : Type) [Fintype ι] (R : ℕ) (S : Set (MvPolynomial ι Q)), card ι ≤ R →
  (∀ P ∈ S, ∃ e ≤ R, P.IsHomogeneous e) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y = 0) →
    ∃ t ≤ iterated_power_tower_bounded_height_finiteness 1 R, ∀ P : MvPolynomial ι Q, P.IsHomogeneous t → P ∈ Ideal.span S
def existence_filter_structure : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (R δ β : ℕ) (F : Matrix κ (Fin δ → ι) Q)
  (G : Matrix μ (Fin β → ι) Q), card ι + δ + β ≤ R → (∀ y, G *ᵥ product_powers β y = 0 → F *ᵥ product_powers δ y = 0 → y = 0) → ∃ Δ ≠ 0,
    (∀ k, closure_under_ops_analytic_closure_operations k (co F G) → Δ ∈ k) ∧ ∀ v : galois_representation_structure_sigma_decomposition_and_lattice, v Δ ≤ wt v (iterated_power_tower_bounded_height_finiteness 2 R) * valuation_subring_not_mem_iff v (co F G) ^ iterated_power_tower_bounded_height_finiteness 2 R ∧ ∀ y ≠ 0, G *ᵥ product_powers β y = 0 →
      v Δ * valuation_subring_not_mem_iff v y ^ δ ≤ wt v (iterated_power_tower_bounded_height_finiteness 2 R) * valuation_subring_not_mem_iff v (co F G) ^ iterated_power_tower_bounded_height_finiteness 2 R * valuation_subring_not_mem_iff v (F *ᵥ product_powers δ y)
def matrix_extension_degree_bound : Prop := ∀ (α ι : Type) [Fintype ι] (k : irreducible_bounded_degree) (r : α → ι → Q), (∀ (s : Q ≃ₐ[k] Q) a, ∃ a', sieve_parameter_conditions (s ∘ r a) (r a')) →
  ∃ G : Matrix ι ι Q, (∀ i, closure_under_ops_analytic_closure_operations k (G i)) ∧ (∀ p, (∀ a, p ⬝ᵥ r a = 0) ↔ p ∈ Submodule.span Q (Set.range G)) ∧
    ∀ H : ℝ, 0 ≤ H → (∀ a, ht (r a) ≤ H) → ∀ i, ht (one_2 (G i)) ≤ card ι * (H + card ι)
def finite_zero_set_witness : Prop := ∀ (α ι : Type) [Fintype ι] (k : irreducible_bounded_degree) (R : ℕ) (H : ℝ) (Y : α → ι → Q), FiniteDimensional ℚ k →
  card ι ≤ R → 0 ≤ H → (∀ a, closure_under_ops_analytic_closure_operations k (Y a) ∧ ht (one_2 (Y a)) ≤ H) → exists_nonvanishing_homogeneous (finrank ℚ k * iterated_power_tower_bounded_height_finiteness 1 R * (H + 1)) fun v => ∀ i j,
    (∀ a, (∀ l, v (Y a l) ≤ 1) → v (Y a i - Y a j) < 1) → ∀ y ∈ Submodule.span Q (Set.range Y), y ≠ 0 → v (y i - y j) < valuation_subring_not_mem_iff v y
def subgroup_bound_via_pairing : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (e : Q →+* ℂ) (S : Set (MvPolynomial (ι ⊕ κ) ℂ)),
  (∀ P ∈ S, ∃ n, P.IsHomogeneous n) → (∀ y, (∀ P ∈ S, P.eval y = 0) → y ∘ Sum.inl = 0 ∨ y ∘ Sum.inr = 0 → y = 0) →
    ∃ C : ℝ, ∀ (a : ι → Q) (b : κ → Q) (s t : ℂ), s • (e ∘ a) ≠ 0 →
      (∀ P ∈ S, P.eval (Sum.elim (s • (e ∘ a)) (t • (e ∘ b))) = 0) → |ht a - ht b| ≤ C

def is_fraction_of_algebraic : Prop := ∀ (T : Type) [AddCommGroup T] (h : T → ℝ) (C : ℝ), (∀ a, 0 ≤ h a) →
  (∀ a b, |h (a + b) + h (a - b) - 2 * h a - h b - h (-b)| ≤ C) → gowers_sphere_energy_bounds h ∧ ∀ a, |h a + h (-a) - 2 * quadratic_limit_function h a| ≤ 4 * C
def frobenius_degree_bound : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ), quadratic_form_property q → (∀ (n : ℤ) a, q (n • a) = n ^ 2 * q a) ∧
  (∀ a b, IsOfFinAddOrder b → q (a + b) = q a) ∧ ∀ S n (t : ℝ), 0 ≤ t → (∀ a ∈ S, q a ≤ t) → ∀ a ∈ galois_setting S n, q a ≤ n ^ 2 * t
def derivation_submodule_filter_derivation_approximation_framework : Prop := ∀ (T : Type) [AddCommGroup T] (U : Submodule Q (T → Q)) (Z S : Set T) (n : ℕ), FiniteDimensional Q U →
  finrank Q U ≤ n → (∀ b, ∃ E ⊆ (U : Set (T → Q)), ∀ a, a + b ∈ Z ↔ ∀ f ∈ E, f a = 0) → galois_setting S n ⊆ Z →
    (AddSubgroup.closure S : Set T) ⊆ Z
def bilinear_orthogonality_extension : Prop := ∀ (ι κ T : Type) [Fintype ι] [Fintype κ] [AddCommGroup T] (x : T → ι → Q) (y : T → κ → Q) L L' e e' p S,
  additive_characteroid_structure x L → additive_characteroid_structure y L' → (∀ a ∈ galois_setting S ((2 * e + 1) ^ card ι * (2 * e' + 1) ^ card κ), p ⬝ᵥ to_function (product_powers e (x a)) (product_powers e' (y a)) = 0) →
    ∀ a ∈ AddSubgroup.closure S, p ⬝ᵥ to_function (product_powers e (x a)) (product_powers e' (y a)) = 0
def transcendence_conditions : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L, additive_characteroid_structure x L →
  (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = epsilon_closure x Γ) ∧
    ∀ k, (∀ i, closure_under_ops_analytic_closure_operations k (L i)) → ∀ a b, CompatibleResidueMapClass k (x a) → CompatibleResidueMapClass k (x b) → CompatibleResidueMapClass k (x (a + b)) ∧ CompatibleResidueMapClass k (x (a - b))
def polynomial_root_separation_bound_number_theoretic_transfer : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (v : galois_representation_structure_sigma_decomposition_and_lattice) (n : ℕ) a b, additive_characteroid_structure x L →
  IsNonarchimedean v → good_basis_data v x L → v n = 1 → n • (a - b) = 0 → approx_mod_integer v (x a) (x b) → sieve_parameter_conditions (x (a - b)) (x 0)
def property_with_bound : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B : ℕ), quadratic_form_property q → {a | B * q a ≤ 1}.encard ≤ B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B ^ 3 * q a) ∧ ∀ (r t : ℕ) (Γ : AddSubgroup T), Module.rank ℤ Γ ≤ r →
    {a ∈ Γ | q a ≤ t}.encard ≤ (B * ((4 * B ^ 3 * t).sqrt + 1) ^ r : ℕ)
def rank_exchange_identity : Prop := ∀ (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) (ε : ℝ), 0 < ε → M.IsSymm →
  (∀ n : Fin r → ℤ, n ≠ 0 → ε ≤ (fun i => (n i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n i : ℝ)) → ∃ n : Matrix (Fin r) (Fin r) ℤ, n.det ≠ 0 ∧
    ∏ j, ((fun i => (n j i : ℝ)) ⬝ᵥ M *ᵥ fun i => (n j i : ℝ)) ≤ r ^ r * M.det
def auxiliary_adjoin_property : Prop := ∀ (T : Type) [AddCommGroup T] (q : T → ℝ) (B r : ℕ) (P : Fin r → T), quadratic_form_property q → 0 < B →
  (∀ a, ¬ IsOfFinAddOrder a → 1 ≤ B * q a) → LinearIndependent ℤ P → 1 ≤ (B * r) ^ r * quadratic_form_entry q P ∧
    ∃ (t : ℝ) (N : ℕ), N ≠ 0 ∧ B * t ≤ (B * r) ^ r * quadratic_form_entry q P ∧ ∀ i, N • P i ∈ AddSubgroup.closure {a | q a ≤ t}
def discrete_subgroup_structural_decomposition : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ S : AddSubgroup E),
  DiscreteTopology Λ → Submodule.span ℝ (Λ : Set E) = ⊤ → Λ ≤ S → IsClosed (S : Set E) → ∃ (U : Submodule ℝ E) (N : ℕ), N ≠ 0 ∧
    (∀ z, z ∈ U ↔ ∀ t : ℝ, t • z ∈ S) ∧ U = Submodule.span ℝ (U ∩ Λ : Set E) ∧ ∀ z ∈ S, ∃ l ∈ Λ, N • z - l ∈ U
def differentiable_division : Prop := ∀ (g : ℕ) (p q b : (Fin g → ℂ) → ℂ), Differentiable ℂ p → Differentiable ℂ q → q ≠ 0 → Continuous b →
  (∀ z, ‖p z‖ ≤ ‖b z‖ * ‖q z‖) → ∃ r, Differentiable ℂ r ∧ p = r * q

def exists_reduction_family : Prop := induction_on_setup fun {ι _ _} _ _ _ k R β x ξ => ∃ (L : arithmetic_geometry_heights ι) (G : Matrix (Fin β → ι) _ Q), bezout_coprime_data k x ξ L G ∧ CompatibleResidueMapClass k (x 0) ∧
  ∀ H, poly_ring_galois_valuation_descent ξ H → ht (co L G) ≤ iterated_power_tower_bounded_height_finiteness 1 R * (H + 1)
def alg_closed_field_property (P : ∀ {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D], irreducible_bounded_degree → ℕ → ℕ → (T → ι → Q) → (D → ι → Q) →
    arithmetic_geometry_heights ι → ℝ → Prop) : Prop := induction_on_setup fun {ι _ _} _ _ _ k R β x ξ =>
  ∀ (L : arithmetic_geometry_heights ι) (G : Matrix (Fin β → ι) _ Q), bezout_coprime_data k x ξ L G → P k R β x ξ L (ht (co L G))
def approximation_height_bound_theta_abelian_variety_heights : Prop := alg_closed_field_property fun _ R _ x _ _ H => gowers_sphere_energy_bounds (ht ∘ x) ∧ ∀ a, ht (x a) ≤ quadratic_limit_function (ht ∘ x) a + iterated_power_tower_bounded_height_finiteness 3 R * (H + 1)
def valuation_bound_condition_theta_abelian_variety_heights : Prop := alg_closed_field_property fun k R _ x _ L H => exists_nonvanishing_homogeneous (finrank ℚ k * iterated_power_tower_bounded_height_finiteness 3 R * (H + 1)) fun v => good_basis_data v x L
def Lw (R d B : ℕ) : Prop := ∀ M β r, 1 ≤ M → M + 4 + β ≤ R → ∀ (K : Type) [Field K] [NumberField K] (f : transcendence_bounded_freeness.Y.cell_lifting_data K M 4 β r),
  finrank ℚ K ≤ d → f.hermitian_complex_structure → ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : transcendence_bounded_freeness.Y.cell_lifting_data K M 4 β r') (H : MvPolynomial (Fin (M + 1)) K),
    f.frobenius_data_unitary_approximation_setup u g ∧ (∃ e ≤ B, H.IsHomogeneous e) ∧ ¬ f.divisibility_at_point (H.map (algebraMap K _)) ∧
      ∀ x : Fin (M + 1) → K, x ≠ 0 → f.is_pull_family x → H.eval x ≠ 0 → ∃ B' ≤ B, 1 + g.size ≤ B' * f.callahan_height x
def product_sd_lower_bound : Prop := alg_closed_field_property fun {ι _ _} _ _ _ k R β x ξ _ _ => ∀ d B, finrank ℚ k ≤ d → Lw R d B → ∃ (H : ℝ) (e : ℕ) (p : tangent_space_structure e ι),
  galois_descent_data_galois_descent_framework β ξ H ∧ e ≤ B ∧ (∃ a, p ⬝ᵥ product_powers e (x a) ≠ 0) ∧ ∀ a, CompatibleResidueMapClass k (x a) → p ⬝ᵥ product_powers e (x a) ≠ 0 → 1 + H ≤ d * B * quadratic_limit_function (ht ∘ x) a
def small_height_finite_set : Prop := parametrization_bound_main_framework.choice_admissibility → induction_on_setup fun k R _ x _ =>
  {a | CompatibleResidueMapClass k (x a) ∧ (ack 8 (R + finrank ℚ k) : ℕ) * quadratic_limit_function (ht ∘ x) a ≤ 1}.encard ≤ (ack 8 (R + finrank ℚ k) : ℕ)
def height_nonneg_seminorm_bound : Prop := induction_on_setup fun _ R β _ ξ => ∀ H, galois_descent_data_galois_descent_framework β ξ H → 0 ≤ H ∧ poly_ring_galois_valuation_descent ξ (iterated_power_tower_bounded_height_finiteness 3 R * (H + 1))
def ultrafilter_limit_structure_probabilistic_independence_bounds_2 : Prop := induction_on_setup fun {_ T _} _ _ _ k R _ x ξ => (∀ Γ : AddSubgroup T, ∃ Γ' : AddSubgroup T, (Γ' : Set T) = epsilon_closure x Γ) ∧
  ∀ d B S (t : ℝ), finrank ℚ k ≤ d → Lw R d B → 0 ≤ t → (∀ a ∈ S, CompatibleResidueMapClass k (x a) ∧ quadratic_limit_function (ht ∘ x) a ≤ t) →
    (∀ b, b ∈ epsilon_closure x (AddSubgroup.closure S)) → 1 ≤ (B + 2 * d) ^ iterated_power_tower_bounded_height_finiteness 4 R * t ∧ poly_ring_galois_valuation_descent ξ ((B + 2 * d) ^ iterated_power_tower_bounded_height_finiteness 4 R * t)
def galois_action_invariance : Prop := induction_on_setup fun {ι T _} _ _ _ k R _ x ξ => ∀ (K : irreducible_bounded_degree) (G : Type) [AddCommGroup G] (ρ : (Q ≃ₐ[K] Q) → G ≃+ G) (ψ : G →+ T)
  (S : Set G) (t H : ℝ), Function.Injective ψ → 0 ≤ t → poly_ring_galois_valuation_descent ξ H → (∀ a ∈ S, (∀ s, ρ s a = a) ∧ CompatibleResidueMapClass k (x (ψ a)) ∧ quadratic_limit_function (ht ∘ x) (ψ a) ≤ t) →
    exists_nonvanishing_homogeneous (finrank ℚ k ^ 3 * iterated_power_tower_bounded_height_finiteness 5 R * (H + t + 1)) fun v => ∀ (s : Q ≃ₐ[K] Q) (n : ℕ) b, (∀ z, v z ≤ 1 → v (s z - z) < 1) → v n = 1 → n • b = 0 →
      b ∈ epsilon_closure (fun a => to_function (x (ψ (ρ s a))) (s ∘ x (ψ a))) (AddSubgroup.closure S) → ρ s b = b
theorem Lw_exists (h : height_bound_dynamical_systems.callahan_height_conjecture) (R d : ℕ) : Lw R d (ack 7 (R + d)) := fun M β r m l K _ _ f k p =>
  have n := ack_mono_right 7 (Nat.add_le_add l k)
  let ⟨r', u, g, H, a, ⟨e, b, b'⟩, c, c'⟩ := h M 4 β r m (by norm_num) K f p
  ⟨r', u, g, H, a, ⟨e, b.trans n, b'⟩, c, fun x x0 x1 C0prime_lower_bound => ⟨_, n, c' x x0 x1 C0prime_lower_bound⟩⟩

end theta_abelian_variety_heights
