module
public import Proofs.field_valuation_data

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace field_data_structure_field_valuation_galois
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem exists_independent_rename (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (field_val : ℝ)
    (law : field_good_constant b c) (he : 1 ≤ e) (h_w_bound_5 : 1 ≤ field_val) (hπ : ∀ k, NumberField.house (π k : L) ≤ field_val)
    (hu : c ^ 4 * field_val ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * field_val * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : product_finite_type → Δ) (zero_set_exists : Loc Z₀) :
    ∃ G : field_data_structure_field_valuation_galois b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.field_val = field_val ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.sign_order_encard_bounds j ω, G.polynomial_closure j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename
    (((k : Fin n) → vec_mod_q D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × vec_mod_q D B₀ ×
      vec_mod_q D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → vec_mod_q D ((q₀ : ℕ) ^ (2 * e * n) * R') × vec_mod_q D B₀)) zero_set_exists
  let G : field_data_structure_field_valuation_galois b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, field_val := field_val, law := law,
      e_at_least_one := he, h_valuation_bound_20 := h_w_bound_5, house_bound_by_infinite_places_place_valuation_product_bounds := hπ, le_u := hu, h_bound_ineq_4 := hB, q0_pow_e_dvd_b0 := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      sign_order_encard_bounds := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      polynomial_closure := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      unit_interval_measure := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.sign_order_encard_bounds j ω, G.polynomial_closure j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end field_data_structure_field_valuation_galois
end additive_combinatorics_sieve.Field
