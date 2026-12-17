module
public import Proofs.witt_kahler_derivation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Module IntermediateField Finset

def twisted_gl_map {R : Type} [CommRing R] [Algebra ℚ R] (δ : R → R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1

def derivation_lift_to_mv_polynomial {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ i, MvPolynomial.X i * ∑ β ∈ p.support, MvPolynomial.monomial β (D i (p.coeff β))

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]

structure ramification_data_heights_valuations_kahler (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) : Type 1 where
  E : Type
  [field : Field E]
  [charZero : CharZero E]
  [algebra : Algebra k E]
  [algebra' : Algebra P.L E]
  [sub_fin_succ : IsScalarTower k P.L E]
  y : K →ₐ[k] E
  independent : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent P.L (y ∘ f)
  adjoin_eq : adjoin P.L (Set.range y) = ⊤
  pd : 𝓑.witt_polynomial_data_index_type ⊕ ι → Derivation k E E
  pd_commutes_algebra_map : ∀ j c, pd j (algebraMap P.L E c) = algebraMap P.L E (P.pd j c)
  pd_vanishes : ∀ j f, pd j (y f) = 0

attribute [instance] ramification_data_heights_valuations_kahler.field ramification_data_heights_valuations_kahler.charZero ramification_data_heights_valuations_kahler.algebra ramification_data_heights_valuations_kahler.algebra' ramification_data_heights_valuations_kahler.sub_fin_succ

variable {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

def ramification_data_heights_valuations_kahler.uniformizer_x (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.E := Y.y 𝓑.t - algebraMap P.L Y.E (P.x p 𝓑.t)

def ramification_data_heights_valuations_kahler.kernel (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.E := (∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l)) / Y.uniformizer_x p

def transition_coefficient_heights_valuations_kahler (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (i : ι) (j : 𝓑.witt_polynomial_data_index_type) : P.L :=
  ∑ a, one_point_coords P (.inr i) a * derived_automorphism P a (P.x (.inl j) 𝓑.t)

def ramification_data_heights_valuations_kahler.derivative_element (i : ι) (n : ℕ) : Y.E :=
  ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr i))^[n] (Y.kernel (.inr i) - ∑ j, transition_coefficient_heights_valuations_kahler P i j • Y.kernel (.inl j))

def ramification_data_heights_valuations_kahler.ramification_power_series {M : Type} [Fintype M] (p : M → ι) : PowerSeries (MvPolynomial M Y.E) :=
  twisted_gl_map (derivation_lift_to_mv_polynomial fun i g => ∑ j, transition_coefficient_heights_valuations_kahler P (p i) j • Y.pd (.inl j) g)
    (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.derivative_element (p i) 0))

structure ramification_filtration : Type 1 where
  Λ : Type
  O : Λ → Subalgebra P.L Y.E
  pt : 𝓑.witt_polynomial_data_index_type ⊕ ι ↪ Λ
  inf : Λ
  composed_vector_nonzero : ∀ p, pt p ≠ inf
  const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f
  upper_range_set_is_closed : ∀ j l, ∀ f ∈ O l, Y.pd j f ∈ O l
  kernel_in_filtration : ∀ p l, l ≠ pt p → l ≠ inf → Y.kernel p ∈ O l
  kernel_minus_inv_uniformizer : ∀ p, Y.kernel p - (Y.uniformizer_x p)⁻¹ ∈ O (pt p)
  kernel_sum_mem_iff : ∀ r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L, (r.sum fun p c => c • Y.kernel p) ∈ O inf ↔ (r.sum fun p c => c • one_point_coords P p) = 0
  inf_split : ∀ (r : 𝓑.witt_polynomial_data_index_type ⊕ ι →₀ P.L) (h : Y.E), (∀ l, l ≠ inf → h ∈ O l) →
    (r.sum fun p c => c • Y.kernel p) + h ∈ O inf → ∃ c, algebraMap P.L Y.E c = h
  eval_exponential_tensor : ∀ p, O (pt p) →ₐ[P.L] PowerSeries P.L
  uniformizer_nonzero : ∀ p, Y.uniformizer_x p ≠ 0
  y_in_ring_derivation_localization_and_maximal_ideal : ∀ p, Y.uniformizer_x p ∈ O (pt p)
  inv_mem : ∀ p p', p ≠ p' → (Y.uniformizer_x p')⁻¹ ∈ O (pt p)
  lagrange_basis_coeff_in_subfield : ∀ p l, Y.y (𝓑.ω l) ∈ O (pt p)
  eval_exp_tensor : ∀ p, eval_exponential_tensor p ⟨_, y_in_ring_derivation_localization_and_maximal_ideal p⟩ = PowerSeries.X
  coeff_exp_tensor : ∀ p l n, PowerSeries.coeff n (eval_exponential_tensor p ⟨_, lagrange_basis_coeff_in_subfield p l⟩) =
    ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l))
  div_mem : ∀ p f, PowerSeries.constantCoeff (eval_exponential_tensor p f) = 0 → (f : Y.E) / Y.uniformizer_x p ∈ O (pt p)

open Classical in
def ramification_filtration.coeff {Y : ramification_data_heights_valuations_kahler P} (𝒪 : ramification_filtration Y) (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (n : ℕ) (f : Y.E) : P.L :=
  if h : f ∈ 𝒪.O (𝒪.pt p) then PowerSeries.coeff n (𝒪.eval_exponential_tensor p ⟨f, h⟩) else 0

def ramification_data_heights_valuations_kahler.corrected_derivative (l : ι) (n : ℕ) (i : ι) : Y.E :=
  Y.derivative_element l n - if l = i then (Y.uniformizer_x (.inr i))⁻¹ ^ (n + 1) else 0

structure matrix_filtration_data (e : ℕ) where
  O : Subalgebra P.L Y.E
  mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L
  upper_range_set_is_closed : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O
  mat_map_eq : ∀ j (f : O), mat ⟨_, upper_range_set_is_closed j f f.2⟩ = (mat f).map (P.pd j)
  kernel_in_filtration : ∀ p, Y.kernel p ∈ O
  mat_filtration : ∀ p a b, mat ⟨_, kernel_in_filtration p⟩ a b ∈ P.sub_2 {p}
  trace_eq_inv : ∀ p, (mat ⟨_, kernel_in_filtration p⟩).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹

open Classical in
def matrix_filtration_data.matrix_of_element {Y : ramification_data_heights_valuations_kahler P} {e : ℕ} (Φ : matrix_filtration_data Y e) (f : Y.E) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  if h : f ∈ Φ.O then Φ.mat ⟨f, h⟩ else 0

def ramification_data_heights_valuations_kahler.power_series_converges_to_power_series_convergence {M : Type} [Fintype M] (p : M → ι) (κ : PowerSeries (MvPolynomial M P.L))
    (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)) : Prop :=
  (∀ l n, PowerSeries.X ^ (n + 1) ∣ γ l n) ∧ ∀ m β, (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β =
    algebraMap P.L Y.E ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ n ∈ range m, (PowerSeries.coeff m (γ l n)).coeff β • Y.derivative_element (p l) n
end Defs

def determinant_trace_identity : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (δ : Derivation ℚ R R),
  (∀ f g, twisted_gl_map δ (f + g) = twisted_gl_map δ f * twisted_gl_map δ g) ∧ (∀ f, δ f = 0 → twisted_gl_map δ f = exponential_power_series_heights_valuations_kahler f) ∧
  (∀ f z m, δ z = f * z → z * PowerSeries.coeff m (twisted_gl_map δ f) = ((m.factorial : ℚ)⁻¹) • δ^[m] z) ∧
  ∀ (R₀ ι : Type) [CommRing R₀] [Algebra ℚ R₀] [Fintype ι] [DecidableEq ι] (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀), (∀ g, Φ (δ g) = (Φ g).map δ₀) → ∀ f,
      (Matrix.of fun a b => PowerSeries.mk fun m => Φ (PowerSeries.coeff m (twisted_gl_map δ f)) a b).det =
        twisted_gl_map δ₀ (Φ f).trace

def coeffwise_derivation_lift : Prop := ∀ (E M : Type) [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E),
  (∃ δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E), ∀ p, δ p = derivation_lift_to_mv_polynomial (fun i => D i) p) ∧
  ∀ (E' : Type) [CommRing E'] [Algebra ℚ E'] (D' : M → Derivation ℚ E' E') (φ : E →+* E'),
    (∀ i g, D' i (φ g) = φ (D i g)) → ∀ f m,
      PowerSeries.coeff m (twisted_gl_map (derivation_lift_to_mv_polynomial fun i => D' i) (MvPolynomial.map φ f)) =
        MvPolynomial.map φ (PowerSeries.coeff m (twisted_gl_map (derivation_lift_to_mv_polynomial fun i => D i) f))

def existence_of_valuation : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K) (ι : Type)
  [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P), Nonempty (ramification_filtration Y)

def adjoin_simple_basis_and_fiber : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K) (ι : Type)
  [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (e : ℕ), Nonempty (matrix_filtration_data Y e)

def valuation_partial_fraction_decomposition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι : Type) [DecidableEq ι] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (𝒪 : ramification_filtration Y),
    (∀ l n i, Y.corrected_derivative l n i ∈ 𝒪.O (𝒪.pt (.inr i))) ∧
    (∀ l n v, v ∉ Set.range 𝒪.pt → Y.derivative_element l n ∈ 𝒪.O v) ∧
    (∀ l j, Y.derivative_element l 0 + transition_coefficient_heights_valuations_kahler P l j • (Y.uniformizer_x (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ (I : Finset ι) (m : ℕ) (f : Y.E), (∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v) →
      (∀ j, Y.uniformizer_x (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) → (∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i))) →
      (∀ i ∈ I, Y.uniformizer_x (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) → ∃ c : P.L, f = algebraMap P.L Y.E c +
        ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.uniformizer_x (.inr i) ^ m * f) • Y.derivative_element i n

def residue_factorization_property : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (𝒪 : ramification_filtration Y) (p : M ↪ ι),
    (∀ m β v, (∀ j, v ≠ 𝒪.pt (.inl j)) → (∀ i, v ≠ 𝒪.pt (.inr (p i))) →
      (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β ∈ 𝒪.O v) ∧
    (∀ m β j, Y.uniformizer_x (.inl j) * (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ i, ∃ χ : PowerSeries (MvPolynomial M Y.E), (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      Y.ramification_power_series p = exponential_power_series_heights_valuations_kahler (MvPolynomial.X i * MvPolynomial.C (Y.uniformizer_x (.inr (p i)))⁻¹) * χ

def existence_of_solution_triple_with_factorization : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (𝒪 : ramification_filtration Y) (p : M ↪ ι),
    ∃ κ γ χ, Y.power_series_converges_to_power_series_convergence p κ γ ∧ p_adic_differential_equation_system MvPolynomial.X
      (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr (p i)) j (Y.corrected_derivative (p l) n (p i)))) κ γ χ

def determinant_divisibility_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P) (e : ℕ) (Φ : matrix_filtration_data Y e)
  (p : M ↪ ι) (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
    Y.power_series_converges_to_power_series_convergence p κ γ → ∀ n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (characteristic_polynomial_value P e)) *
        (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
          γ l j • (Φ.matrix_of_element (Y.derivative_element (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
      exponential_power_series_heights_valuations_kahler (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) * power_series_construction P p (characteristic_polynomial_value P e)

def valuation_bound_existence_heights_valuations_kahler_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : witt_polynomial_data k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)) (Y : ramification_data_heights_valuations_kahler P)
  (p : M ↪ ι),
    (∀ 𝒪 : ramification_filtration Y, ∃ Γ, ∀ S, valuation_subring_condition_heights_valuations_kahler P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      𝒪.coeff (.inr (p i)) j (Y.corrected_derivative (p l) n (p i)) ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3) ∧
    ∀ (e : ℕ) (Φ : matrix_filtration_data Y e), ∃ Γ, ∀ S, valuation_subring_condition_heights_valuations_kahler P p Γ S → ∀ (l : M) (n : ℕ) a b,
      Φ.matrix_of_element (Y.derivative_element (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def exponential_map_derivation : Prop := dual_number_ring_hom → determinant_trace_identity
def implication_chain_to_heights_valuations_kahler_2 : Prop := basis_properties_conjecture → prolongation_matrix_nonsingular → valuation_partial_fraction_decomposition
def subring_coefficient_closure : Prop := determinant_trace_identity → coeffwise_derivation_lift → valuation_partial_fraction_decomposition → residue_factorization_property
def implication_chain_to_heights_valuations_kahler_4 : Prop := valuation_partial_fraction_decomposition → residue_factorization_property → existence_of_solution_triple_with_factorization
def derivation_matrix_constructions : Prop := determinant_trace_identity → coeffwise_derivation_lift → determinant_divisibility_condition
def main_implication_chain_heights_valuations_kahler_3 : Prop :=
  joint_extension_property → existence_of_valuation → adjoin_simple_basis_and_fiber → existence_of_solution_triple_with_factorization → determinant_divisibility_condition → valuation_bound_existence_heights_valuations_kahler_3 → matrix_power_series_divisibility

end valuation_height_bounds_4.heights_valuations_kahler
