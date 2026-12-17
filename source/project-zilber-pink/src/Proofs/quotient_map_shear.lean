module
public import Proofs.power_series_lift_construction
import Proofs.independent_family_props

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.basis_representation_round_trip
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)


namespace quotient_map_properties

theorem coordinate_map_sub (q : ℕ) (x y : 𝓞 L) : basis_repr_to_zmod b q (x - y) = basis_repr_to_zmod b q x - basis_repr_to_zmod b q y := by
  simpa [encode_hom_coe_apply b] using (encode_add_monoid_hom b q).map_sub x y

theorem coeff_eq_iff_congruent (q : ℕ) (x y : 𝓞 L) :
    basis_repr_to_zmod b q x = basis_repr_to_zmod b q y ↔ x - y ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← coeff_eq_zero_iff_dvd b, coordinate_map_sub, sub_eq_zero]

theorem quotient_lift_error_in_ideal (q : ℕ) [NeZero q] (r : uniform_ball D q) (ρ : 𝓞 L) :
    inv_apply_2 b r + ρ - inv_apply_2 b (r + basis_repr_to_zmod b q ρ) ∈ Ideal.span {((q : ℕ) : 𝓞 L)} := by
  rw [← coeff_eq_zero_iff_dvd b, coordinate_map_sub, encode_additive b, coeff_reduction_divisor b, coeff_reduction_divisor b, sub_self]

def mod_p_real (b : Module.Basis D ℤ (𝓞 L)) (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : uniform_ball D q) : 𝓞 L :=
  (Ideal.mem_span_singleton'.1 (quotient_lift_error_in_ideal (b := b) q r ρ)).choose

theorem division_witness_mul_q_eq (q : ℕ) [NeZero q] (ρ : 𝓞 L) (r : uniform_ball D q) :
    mod_p_real b q ρ r * (q : 𝓞 L) = inv_apply_2 b r + ρ - inv_apply_2 b (r + basis_repr_to_zmod b q ρ) :=
  (Ideal.mem_span_singleton'.1 (quotient_lift_error_in_ideal (b := b) q r ρ)).choose_spec

def prod_shear_equiv (ρ ζ : 𝓞 L) : uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀ ≃ uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀ :=
  Equiv.prodShear (Equiv.addRight (basis_repr_to_zmod b G.has_sesquilinear_decomposition ρ))
    fun r => Equiv.addRight (basis_repr_to_zmod b G.B₀ (ζ + (G.R' : 𝓞 L) * G.restrict_last_coords * mod_p_real b G.has_sesquilinear_decomposition ρ r))

theorem shear_equiv_additive_property (ρ ζ l : 𝓞 L) (p : uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀) :
    basis_repr_to_zmod b (G.M 0) (l + G.restrict_last_coords * inv_apply_2 b (prod_shear_equiv G ρ ζ p).1 + (G.S : 𝓞 L) * inv_apply_2 b (prod_shear_equiv G ρ ζ p).2) =
      basis_repr_to_zmod b (G.M 0) (l + G.restrict_last_coords * inv_apply_2 b p.1 + (G.S : 𝓞 L) * inv_apply_2 b p.2) +
        basis_repr_to_zmod b (G.M 0) (ρ * G.restrict_last_coords + ζ * (G.S : 𝓞 L)) := by
  obtain ⟨r, z⟩ := p
  simp only [prod_shear_equiv, Equiv.prodShear_apply, Equiv.coe_addRight]
  set κ := mod_p_real b G.has_sesquilinear_decomposition ρ r
  set w := ζ + (G.R' : 𝓞 L) * G.restrict_last_coords * κ
  have h1 := division_witness_mul_q_eq (b := b) G.has_sesquilinear_decomposition ρ r
  have h2 : inv_apply_2 b (z + basis_repr_to_zmod b G.B₀ w) - (inv_apply_2 b z + w) ∈ Ideal.span {((G.B₀ : ℕ) : 𝓞 L)} := by
    rw [← coeff_eq_iff_congruent (b := b), coeff_reduction_divisor b, encode_additive b _ (inv_apply_2 b z) w, coeff_reduction_divisor b]
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton'.1 h2
  have hQ : ((G.has_sesquilinear_decomposition : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.R' : 𝓞 L) := by
    simp only [field_data_structure_field_valuation_galois.has_sesquilinear_decomposition, field_data_structure_field_valuation_galois.S]; push_cast; ring
  have hM : ((G.M 0 : ℕ) : 𝓞 L) = (G.S : 𝓞 L) * (G.B₀ : 𝓞 L) := by
    simp only [field_data_structure_field_valuation_galois.M, field_data_structure_field_valuation_galois.S, Nat.sub_zero]; push_cast; ring
  rw [hQ] at h1
  rw [← encode_additive b, coeff_eq_iff_congruent (b := b), Ideal.mem_span_singleton']
  refine ⟨μ, ?_⟩
  rw [hM]
  linear_combination (G.S : 𝓞 L) * hμ - G.restrict_last_coords * h1

end quotient_map_properties

open quotient_map_properties in
theorem measure_invariance_under_lattice_shift {t : Fin G.N → 𝓞 L} (ht : ∀ j, t j ∈ Ideal.span {G.restrict_last_coords, (G.S : 𝓞 L)})
    (S' : Set (Fin G.N → uniform_ball D (G.M 0))) :
    probability_x (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') =
      probability_x (fun ω => (fun j : Fin G.N => top G j ω + basis_repr_to_zmod b (G.M 0) (t j)) ∈ S') := by
  classical
  choose ρ ζ h_rho_le_norm using fun j => Ideal.mem_span_pair.1 (ht j)
  let Y := fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
    fun j : Fin G.N => (G.right_divisibility j ω, G.polynomial_closure j ω))
  let Φ := (Equiv.refl ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k))).prodCongr
    ((Equiv.refl (uniform_ball D G.B₀)).prodCongr ((Equiv.refl (uniform_ball D G.has_sesquilinear_decomposition)).prodCongr
      (Equiv.piCongrRight fun j : Fin G.N => prod_shear_equiv G (ρ j) (ζ j))))
  let F : ((k : Fin G.n) → uniform_ball D (G.modulus_exponent_shifted k)) × uniform_ball D G.B₀ × uniform_ball D G.has_sesquilinear_decomposition ×
      (Fin G.N → uniform_ball D G.has_sesquilinear_decomposition × uniform_ball D G.B₀) → Fin G.N → uniform_ball D (G.M 0) := fun y j =>
    basis_repr_to_zmod b (G.M 0) ((∑ k : Fin G.n, (G.s : 𝓞 L) ^ (k : ℕ) * inv_apply_2 b (y.1 k)) +
      G.restrict_last_coords * inv_apply_2 b (y.2.2.2 j).1 + (G.S : 𝓞 L) * inv_apply_2 b (y.2.2.2 j).2)
  have hF : ∀ ω, (fun j : Fin G.N => top G j ω) = F (Y ω) := by
    intro ω; funext j
    simp only [top, lam, F, Y, Finset.sum_range]
  have h_mem_phi : ∀ y, F (Φ y) = fun j => F y j + basis_repr_to_zmod b (G.M 0) (t j) := by
    intro y; funext j
    rw [← h_rho_le_norm j]
    exact shear_equiv_additive_property G _ _ _ _
  have hU : proper_analytic_action_data Y := G.equiv_extension_preserves_injectivity
  have hU' : proper_analytic_action_data fun ω => Φ (Y ω) := independent_family_measure.equiv_preserves_valid_config hU Φ
  have e1 := modular_update_probability.uniform_probability_expectation hU (fun y => F y ∈ S')
  have e2 := modular_update_probability.uniform_probability_expectation hU' (fun y => F y ∈ S')
  have l1 : probability_x (fun ω => (fun j : Fin G.N => top G j ω) ∈ S') = probability_x (fun ω => F (Y ω) ∈ S') := by
    congr 1; funext ω; rw [hF]
  have choice_q_H_pi_bound : probability_x (fun ω => (fun j : Fin G.N => top G j ω + basis_repr_to_zmod b (G.M 0) (t j)) ∈ S') =
      probability_x (fun ω => F (Φ (Y ω)) ∈ S') := by
    have hF' : ∀ ω (j : Fin G.N), top G j ω = F (Y ω) j := fun ω j => congrFun (hF ω) j
    congr 1; funext ω; rw [h_mem_phi]; simp only [hF']
  exact l1.trans (e1.trans (e2.symm.trans choice_q_H_pi_bound.symm))

end additive_combinatorics_sieve.Field.basis_representation_round_trip
