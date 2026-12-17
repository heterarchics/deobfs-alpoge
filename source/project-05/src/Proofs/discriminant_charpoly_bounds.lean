module
public import Proofs.taylor_remainder_polynomial
public import Proofs.ring_filtration_operations
public import Proofs.local_diophantine_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.discriminant_charpoly_lift
open Polynomial
open taylor_remainder_coprime (weighted_partial_product_coeff divx_comp_eval_identity coeff_beyond_degree_vanishes derivative_eval_mapped_split_poly
  distinct_roots_product_nonzero constant_term_nonzero_for_split_poly nat_degree_linear_product)

section section_scope_9
variable {B : Type} [CommRing B]

open Classical in
def discr_of_monic (m a : B[X]) : B := if hm : m.Monic then (left_mul_matrix_adjoin_root hm a).trace else 0

open Classical in
def charpoly_of_monic (m a : B[X]) : B[X] := if hm : m.Monic then (left_mul_matrix_adjoin_root hm a).charpoly else 0

theorem discr_charpoly_split_eval {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (discr_of_monic m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (charpoly_of_monic m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  rw [discr_of_monic, charpoly_of_monic, dif_pos hm, dif_pos hm]
  exact trace_charpoly_eval_split hm a χ ρ hρ hm'

theorem coprime_from_unit_constant_term {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((charpoly_of_monic m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  rw [charpoly_of_monic, dif_pos hm] at h
  exact is_coprime_via_comp_unit a (charpoly_comp_divisibility hm a) χ h

theorem discr_charpoly_valuation_bound (Φ : filtration_structure_local_embedding_approximation B) {m a : B[X]} (hm : m.Monic) {b : ℕ} (h₁ : Φ.lift_finsupp_to_mvpolynomial.F b m) (h₂ : Φ.lift_finsupp_to_mvpolynomial.F b a) :
    Φ.F (filtration_structure_local_embedding_approximation.aux_bound_two b) (discr_of_monic m a) ∧ Φ.lift_finsupp_to_mvpolynomial.F (filtration_structure_local_embedding_approximation.aux_bound_two b) (charpoly_of_monic m a) := by
  rw [discr_of_monic, charpoly_of_monic, dif_pos hm, dif_pos hm]
  exact ⟨Φ.filter_matrix_poly_trace hm h₁ h₂, Φ.filter_matrix_poly_charpoly hm h₁ h₂⟩

end section_scope_9

section construction_data_structure_matrix_quadratic_forms
variable {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ)

def charpoly_of_component (i : ζ) : B[X] := charpoly_of_monic (𝒞.substitution_preserves_property i) (𝒞.θ i)

def derivative_comp_charpoly (i : ζ) : B[X] := (derivative (charpoly_of_component 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def key_element : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (charpoly_of_monic 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (charpoly_of_monic (𝒞.substitution_preserves_property i) (derivative (𝒞.substitution_preserves_property i))).coeff 0) *
    (∏ i, (charpoly_of_monic (𝒞.substitution_preserves_property i) (derivative_comp_charpoly 𝒞 i)).coeff 0) *
    (∏ i, (charpoly_of_monic (𝒞.substitution_preserves_property i) (𝒞.e' i)).coeff 0) * discr_of_monic 𝒞.W (𝒞.e ^ k₂)

theorem key_element_divisibility :
    𝒞.D ∣ key_element 𝒞 k₂ ∧ 𝒞.vp ∣ key_element 𝒞 k₂ ∧ 𝒞.β ∣ key_element 𝒞 k₂ ∧
      (charpoly_of_monic 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ key_element 𝒞 k₂ ∧
      (∀ i, (charpoly_of_monic (𝒞.substitution_preserves_property i) (derivative (𝒞.substitution_preserves_property i))).coeff 0 ∣ key_element 𝒞 k₂) ∧
      (∀ i, (charpoly_of_monic (𝒞.substitution_preserves_property i) (derivative_comp_charpoly 𝒞 i)).coeff 0 ∣ key_element 𝒞 k₂) ∧
      (∀ i, (charpoly_of_monic (𝒞.substitution_preserves_property i) (𝒞.e' i)).coeff 0 ∣ key_element 𝒞 k₂) ∧
      discr_of_monic 𝒞.W (𝒞.e ^ k₂) ∣ key_element 𝒞 k₂ := by
  unfold key_element
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {𝒞 k₂} in
theorem unit_implies_separable (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (key_element 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.substitution_preserves_property i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := key_element_divisibility 𝒞 k₂
  have hd : ∀ x, x ∣ key_element 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_from_unit_constant_term hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_from_unit_constant_term (h_convolution_2 i) _ χ (hd _ (h5 i))

variable {𝒞 k₂} in
theorem key_element_nonzero (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (hg : S.span_relation_weighted_sum_generators k₂) : χ (key_element 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨diff_times_count, weighted_support_sup, h_decay_bound, small_power_threshold, ge, small_power_threshold_2⟩ := hg
  have h4 : χ ((charpoly_of_monic 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval hW _ χ S.inj.1 S.transfer_solution.1).2 fun a => by
      rw [derivative_eval_mapped_split_poly χ S.transfer_solution.1 a]
      exact distinct_roots_product_nonzero S.inj.1 a
  have h5 : ∀ i, χ ((charpoly_of_monic (𝒞.substitution_preserves_property i) (derivative (𝒞.substitution_preserves_property i))).coeff 0) ≠ 0 := fun i =>
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval (h_convolution_2 i) _ χ (S.inj.2 i) (S.transfer_solution.2 i)).2 fun σ => by
      rw [derivative_eval_mapped_split_poly χ (S.transfer_solution.2 i) σ]
      exact distinct_roots_product_nonzero (S.inj.2 i) σ
  have reduction_coordinate_height_dichotomy : ∀ i, χ ((charpoly_of_monic (𝒞.substitution_preserves_property i) (derivative_comp_charpoly 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval (h_convolution_2 i) _ χ (S.inj.2 i) (S.transfer_solution.2 i)).2 fun σ => by
      have hd := derivative_eval_mapped_split_poly χ (discr_charpoly_split_eval (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2 σ
      rw [derivative_comp_charpoly, eval₂_comp]
      exact hd ▸ distinct_roots_product_nonzero (small_power_threshold i) σ
  have h7 : ∀ i, χ ((charpoly_of_monic (𝒞.substitution_preserves_property i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval (h_convolution_2 i) _ χ (S.inj.2 i) (S.transfer_solution.2 i)).2 (ge i)
  have z_sub_x_ne_zero : χ (discr_of_monic 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(discr_charpoly_split_eval hW _ χ S.inj.1 S.transfer_solution.1).1]
    simpa only [eval₂_pow] using small_power_threshold_2
  simp only [key_element, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero diff_times_count weighted_support_sup) h_decay_bound) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => reduction_coordinate_height_dichotomy i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) z_sub_x_ne_zero

abbrev away_localization_taylor_remainder_coprime : Type := Localization.Away (key_element 𝒞 k₂)

def inverse_in_localization_taylor_remainder_coprime (x : B) : away_localization_taylor_remainder_coprime 𝒞 k₂ := Ring.inverse (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) x)

def pseudo_division_poly (m a : B[X]) : (away_localization_taylor_remainder_coprime 𝒞 k₂)[X] :=
  C (-inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ ((charpoly_of_monic m a).coeff 0)) *
    (divX ((charpoly_of_monic m a).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂)))).comp (a.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂)))

variable (k₁ : ℕ)

def case_poly_family (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (away_localization_taylor_remainder_coprime 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) 𝒞.vp),
        C (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.β * inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))]
      (Sum.elim (fun l => C (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.sc_nnreal v.2)).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂)),
          C (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) 𝒞.vp) *
            (pseudo_division_poly 𝒞 k₂ (𝒞.substitution_preserves_property v.2) (derivative_comp_charpoly 𝒞 v.2)).comp
              ((𝒞.sc_nnreal v.2).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))),
          C (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) 𝒞.vp) *
            ((pseudo_division_poly 𝒞 k₂ (𝒞.substitution_preserves_property v.2) (𝒞.e' v.2)).comp ((𝒞.sc_nnreal v.2).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) *
              (pseudo_division_poly 𝒞 k₂ (𝒞.substitution_preserves_property v.2) (derivative_comp_charpoly 𝒞 v.2)).comp
                ((𝒞.sc_nnreal v.2).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))))] v.1)

def localized_solution_data_construction {R : Type} [CommRing R] {χ : B →+* R} (φ : away_localization_taylor_remainder_coprime 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) : local_data_structure_local_embedding_approximation_3 R η ζ A E where
  s := S.s
  sc_nnreal i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) * (𝒞.off_diagonal_block i).eval₂ χ (S.ρ i σ)
  case_2 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  rational_units_to_U_map a := φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.β * inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (pseudo_division_poly 𝒞 k₂ (𝒞.substitution_preserves_property i) (derivative_comp_charpoly 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((pseudo_division_poly 𝒞 k₂ (𝒞.substitution_preserves_property i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (pseudo_division_poly 𝒞 k₂ (𝒞.substitution_preserves_property i) (derivative_comp_charpoly 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  fin_function_fin_equiv_combinatorics := χ 𝒞.vp * φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ (discr_of_monic 𝒞.W (𝒞.e ^ k₂)))

abbrev coefficient_index_type_taylor_remainder_coprime (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def tail_sum_localized_def (i : ζ) (u : away_localization_taylor_remainder_coprime 𝒞 k₂) (a : B[X]) (k : ℕ) : away_localization_taylor_remainder_coprime 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((charpoly_of_component 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) ((charpoly_of_component 𝒞 i).coeff j) *
      (u * algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) (discr_of_monic (𝒞.substitution_preserves_property i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def resultant_coefficient_map_taylor_remainder_coprime : coefficient_index_type_taylor_remainder_coprime η ζ (∑ i, (𝒞.substitution_preserves_property i).natDegree) 𝒞.W.natDegree → away_localization_taylor_remainder_coprime 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) 𝒞.vp * inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ (discr_of_monic 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) ((charpoly_of_component 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => tail_sum_localized_def 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => tail_sum_localized_def 𝒞 k₂ x.1 (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.off_diagonal_block x.1) x.2) <|
  Sum.elim (fun x => (charpoly_of_monic (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) (case_poly_family 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => discr_of_monic (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) (∏ j, case_poly_family 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : away_localization_taylor_remainder_coprime 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂)) = χ)
include hφ

theorem phi_agrees_with_chi (x : B) : φ (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem inverse_times_chi_is_one {x : B} (hx : x ∣ key_element 𝒞 k₂) : φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← phi_agrees_with_chi hφ, ← map_mul, inverse_in_localization_taylor_remainder_coprime, Ring.inverse_mul_cancel _ hu, map_one]

theorem resultant_eval_unit {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (charpoly_of_monic m a).coeff 0 ∣ key_element 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (pseudo_division_poly 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) ((charpoly_of_monic m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (charpoly_of_monic m a) = 0 := by
    rw [← eval_map, (discr_charpoly_split_eval hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := divx_comp_eval_identity φ ((charpoly_of_monic m a).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂)))
    (a.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) (u := inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ ((charpoly_of_monic m a).coeff 0))
    (by rw [coeff_map, inverse_in_localization_taylor_remainder_coprime, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem constructed_poly_is_in_ideal {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) :
    S.tendsto_cubic_bound (localized_solution_data_construction 𝒞 k₂ k₁ φ S) := by
  have hD := inverse_times_chi_is_one hφ (key_element_divisibility 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [localized_solution_data_construction] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem lifted_g_prime_identity (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (i : ζ) (σ : E i) :
    (localized_solution_data_construction 𝒞 k₂ k₁ φ S).g' i σ = (derivative_comp_charpoly 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := derivative_eval_mapped_split_poly χ (discr_charpoly_split_eval (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2 σ
  rw [derivative_comp_charpoly, eval₂_comp]
  exact hd.symm

theorem constructed_poly_property (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) : (localized_solution_data_construction 𝒞 k₂ k₁ φ S).valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ := by
  obtain ⟨hD, boolean_component_weight, hβ, -, -, hθ, he, pred_trace⟩ := key_element_divisibility 𝒞 k₂
  have hD' := inverse_times_chi_is_one hφ hD
  have hv' := inverse_times_chi_is_one hφ boolean_component_weight
  have hβ' := inverse_times_chi_is_one hφ hβ
  have h_trace_eq_rank := inverse_times_chi_is_one hφ pred_trace
  have h_val_lt_one_4 : (φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
  have ceiling_quotient_formula : ∀ {w u y : R}, u * y = 1 → w * u * y = w := fun h => by rw [mul_assoc, h, mul_one]
  have degree_formula_local_embedding_approximation : ∀ {w u v x y : R}, u * x = 1 → v * y = 1 → w * (u * v) * (x * y) = w := fun {w u v x y} h1 h2 => by
    linear_combination (w * v * y) * h1 + w * h2
  refine ⟨fun i a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · rw [lifted_g_prime_identity k₁ hφ h_convolution_2]
    exact ceiling_quotient_formula (resultant_eval_unit hφ (h_convolution_2 i) _ (hθ i) (S.inj.2 i) (S.transfer_solution.2 i) (S.s i a))
  · rw [lifted_g_prime_identity k₁ hφ h_convolution_2]
    exact degree_formula_local_embedding_approximation (resultant_eval_unit hφ (h_convolution_2 i) _ (he i) (S.inj.2 i) (S.transfer_solution.2 i) (S.s i a))
      (resultant_eval_unit hφ (h_convolution_2 i) _ (hθ i) (S.inj.2 i) (S.transfer_solution.2 i) (S.s i a))
  · simp only [localized_solution_data_construction, map_mul, map_pow]
    linear_combination (φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_val_lt_one_4
  · have hs : ∑ a, (localized_solution_data_construction 𝒞 k₂ k₁ φ S).case_2 a ^ k₂ = χ (discr_of_monic 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(discr_charpoly_split_eval hW _ χ S.inj.1 S.transfer_solution.1).1]
      simp only [localized_solution_data_construction, eval₂_pow]
    rw [hs]
    exact ceiling_quotient_formula h_trace_eq_rank

theorem lifted_identity {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (localized_solution_data_construction 𝒞 k₂ k₁ φ S).indexed_scalar_family j a = (case_poly_family 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := phi_agrees_with_chi hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [local_data_structure_local_embedding_approximation_3.indexed_scalar_family, case_poly_family, localized_solution_data_construction, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [local_data_structure_local_embedding_approximation_3.indexed_scalar_family, case_poly_family, localized_solution_data_construction, eval₂_map, hφ, h']
  · fin_cases f <;> simp [local_data_structure_local_embedding_approximation_3.indexed_scalar_family, case_poly_family, localized_solution_data_construction, eval₂_map, eval₂_comp, hφ, h', S.sc_nnreal]

theorem coeff_phi_matches_product_coeff (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) ((charpoly_of_component 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).sc_nnreal i σ))).coeff k := by
  rw [phi_agrees_with_chi hφ, ← coeff_map]
  exact congrArg (coeff · k) (discr_charpoly_split_eval (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2

theorem coeff_identity (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (i : ζ) (u : away_localization_taylor_remainder_coprime 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (tail_sum_localized_def 𝒞 k₂ i u a k) = ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).lagrange_basis_polynomial_lagrange_interp_polynomials i b).coeff k := by
  have h' := phi_agrees_with_chi hφ
  have hG : (charpoly_of_component 𝒞 i).map χ = ∏ τ, (X - C ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).sc_nnreal i τ)) :=
    (discr_charpoly_split_eval (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2
  have hn : (∏ τ, (X - C ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).sc_nnreal i τ))).natDegree <
      (charpoly_of_component 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [local_data_structure_local_embedding_approximation_3.lagrange_basis_polynomial_lagrange_interp_polynomials, weighted_partial_product_coeff _ _ hn, tail_sum_localized_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (discr_charpoly_split_eval (h_convolution_2 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.transfer_solution.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [localized_solution_data_construction, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem W_map_composition_product {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) :
    (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.transfer_solution.1]

theorem coeff_phi_matches_product (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((charpoly_of_monic (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) (case_poly_family 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).indexed_scalar_family j a))).coeff k := by
  rw [← coeff_map, (discr_charpoly_split_eval (hW.map _) (case_poly_family 𝒞 k₂ k₁ j) φ S.inj.1 (W_map_composition_product hφ S)).2]
  simp only [lifted_identity k₁ hφ S]

theorem phi_product_expansion_sum (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (discr_of_monic (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) (∏ j, case_poly_family 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (localized_solution_data_construction 𝒞 k₂ k₁ φ S).indexed_scalar_family j a ^ μ j := by
  rw [(discr_charpoly_split_eval (hW.map _) _ φ S.inj.1 (W_map_composition_product hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, lifted_identity k₁ hφ S]

theorem range_phi_equals (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) :
    Set.range (fun x => φ (resultant_coefficient_map_taylor_remainder_coprime 𝒞 k₂ k₁ x)) = (localized_solution_data_construction 𝒞 k₂ k₁ φ S).triple_from_pair := by
  have combined_param : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.transfer_solution.1, nat_degree_linear_product, Finset.card_univ]
  have pi_form_sum : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.substitution_preserves_property i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.substitution_preserves_property i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_convolution_2 i).natDegree_map χ, S.transfer_solution.2 i, nat_degree_linear_product, Finset.card_univ]
  have lie_algebra_map_abbrev : ∀ i b, ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).lagrange_basis_polynomial_lagrange_interp_polynomials i b).natDegree ≤ ∑ i, (𝒞.substitution_preserves_property i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((nat_degree_linear_product _ _).trans_le ((Finset.card_le_univ _).trans (pi_form_sum i)))
  have h0 : φ (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂) 𝒞.vp * inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ (discr_of_monic 𝒞.W (𝒞.e ^ k₂))) =
      (localized_solution_data_construction 𝒞 k₂ k₁ φ S).fin_function_fin_equiv_combinatorics := by
    rw [map_mul, phi_agrees_with_chi hφ]
    rfl
  have h1 := coeff_phi_matches_product_coeff k₁ hφ h_convolution_2 S
  have h2 := fun i => coeff_identity k₁ hφ h_convolution_2 S i 1 (𝒞.e' i) ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => coeff_identity k₁ hφ h_convolution_2 S i (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.off_diagonal_block i)
    ((localized_solution_data_construction 𝒞 k₂ k₁ φ S).ep' i * (localized_solution_data_construction 𝒞 k₂ k₁ φ S).z i) fun σ => by
      rw [eval₂_mul, mul_left_comm]
      rfl
  have h4 := coeff_phi_matches_product k₁ hφ hW S
  have h5 := phi_product_expansion_sum k₁ hφ hW S
  have lt : ∀ k d : ℕ, min k (d + 1) < d + 2 := fun k d => by omega
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ, rfl⟩
    · exact .inl h0
    · exact .inr (.inl ⟨i, k, .inl (h1 i k)⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inl (h2 i k))⟩)
    · exact .inr (.inl ⟨i, k, .inr (.inr (h3 i k))⟩)
    · exact .inr (.inr (.inl ⟨j, k, h4 j k⟩))
    · exact .inr (.inr (.inr ⟨fun j => μ j, fun j => (μ j).2.trans_eq combined_param.symm, h5 _⟩))
  · rintro _ (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩)
    · exact ⟨.inl (), h0⟩
    · exact ⟨.inr (.inl (i, ⟨_, lt k _⟩)),
        (h1 i _).trans (coeff_beyond_degree_vanishes ((nat_degree_linear_product _ _).trans_le (pi_form_sum i)) k).symm⟩
    · exact ⟨.inr (.inr (.inl (i, ⟨_, lt k _⟩))), (h2 i _).trans (coeff_beyond_degree_vanishes (lie_algebra_map_abbrev i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inl (i, ⟨_, lt k _⟩)))), (h3 i _).trans (coeff_beyond_degree_vanishes (lie_algebra_map_abbrev i _) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inl (j, ⟨_, lt k _⟩))))),
        (h4 j _).trans (coeff_beyond_degree_vanishes ((nat_degree_linear_product _ _).trans_le combined_param.le) k).symm⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr fun j => ⟨μ j, (hμ j).trans_eq combined_param⟩)))), h5 μ⟩

end Point

def discriminant_factor_list : Fin 5 ⊕ Fin 3 × ζ → B :=
  Sum.elim ![𝒞.D, 𝒞.vp, 𝒞.β, (charpoly_of_monic 𝒞.W (derivative 𝒞.W)).coeff 0, discr_of_monic 𝒞.W (𝒞.e ^ k₂)] fun v =>
    (charpoly_of_monic (𝒞.substitution_preserves_property v.2) (![derivative (𝒞.substitution_preserves_property v.2), derivative_comp_charpoly 𝒞 v.2, 𝒞.e' v.2] v.1)).coeff 0

omit [Fintype η] in
theorem discriminant_eq_product_of_factors : key_element 𝒞 k₂ = ∏ i, discriminant_factor_list 𝒞 k₂ i := by
  simp only [key_element, discriminant_factor_list, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end construction_data_structure_matrix_quadratic_forms

open filtration_structure_local_embedding_approximation

def bound_step_1 (G : ℕ) : ℕ :=
  aux_bound_two G + 1 + (aux_bound_two G + 1) * G + (aux_bound_two G + 1) + (G + G + aux_bound_two G * G) + G * G + G + 1
def bound_step_2 (G : ℕ) : ℕ := aux_bound_two (bound_step_1 G) * aux_bound_two (bound_step_1 G) + aux_bound_two (bound_step_1 G) + G
def bound_step_3 (G : ℕ) : ℕ := (5 + 3 * G) * bound_step_2 G
def bound_step_4 (G : ℕ) : ℕ := 1 + (aux_bound_two (bound_step_1 G) + aux_bound_two (bound_step_1 G) * bound_step_1 G + aux_bound_two (bound_step_1 G))
def bound_step_5 (G : ℕ) : ℕ := G + (2 * (bound_step_4 G + bound_step_4 G * G + bound_step_4 G) + G * G + 2 * G + 3)
def bound_step_6 (G : ℕ) : ℕ := (3 + 4 * G) * (G * bound_step_5 G) + bound_step_5 G + G
def bound_step_7 (G : ℕ) : ℕ :=
  aux_bound_two (bound_step_6 G) * aux_bound_two (bound_step_6 G) + aux_bound_two (bound_step_6 G) + (bound_step_2 G + (1 + bound_step_2 G) + aux_bound_two G) + G + 1
def final_degree_bound_discriminant_charpoly_lift (G : ℕ) : ℕ :=
  bound_step_7 G * (bound_step_3 G + 1) + bound_step_3 G + bound_step_7 G + 3 * (G * (G * G + 2)) + (3 + 4 * G) * (G + 2) + (G + 1) ^ (3 + 4 * G) + 1

theorem discriminant_degree_bound_main {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (Φ : filtration_structure_local_embedding_approximation B) (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ) {k₁ k₂ G : ℕ}
    (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) (hG : k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G)
    (h_remaining_11 : Φ.F G 𝒞.D) (h_val_vp : Φ.F G 𝒞.vp) (sβ : Φ.F G 𝒞.β) (sigma_mem_W_iff : Φ.lift_finsupp_to_mvpolynomial.F G 𝒞.W) (h_be : Φ.lift_finsupp_to_mvpolynomial.F G 𝒞.be)
    (pointwise_eq_of_set_family : Φ.lift_finsupp_to_mvpolynomial.F G 𝒞.e) (cross_term_matrix : ∀ j, Φ.lift_finsupp_to_mvpolynomial.F G (𝒞.y j)) (coeff_true_branch : ∀ i, Φ.lift_finsupp_to_mvpolynomial.F G (𝒞.sc_nnreal i)) (h_substitution_preserves : ∀ i, Φ.lift_finsupp_to_mvpolynomial.F G (𝒞.substitution_preserves_property i))
    (h_admissibility : ∀ i, Φ.lift_finsupp_to_mvpolynomial.F G (𝒞.off_diagonal_block i)) (h_sigma_mem_w : ∀ i, Φ.lift_finsupp_to_mvpolynomial.F G (𝒞.θ i)) (h_mem_7 : ∀ i, Φ.lift_finsupp_to_mvpolynomial.F G (𝒞.e' i)) :
    ∃ hD : Φ.F (bound_step_3 G) (key_element 𝒞 k₂), ∀ x, (Φ.adjoin_inverse_eval hD).F (bound_step_7 G) (resultant_coefficient_map_taylor_remainder_coprime 𝒞 k₂ k₁ x) := by
  classical
  have up : ∀ {q a}, Φ.lift_finsupp_to_mvpolynomial.F a q → a ≤ bound_step_1 G → Φ.lift_finsupp_to_mvpolynomial.F (bound_step_1 G) q := Φ.lift_finsupp_to_mvpolynomial.mono
  have transfer_structure_congruence : G + 1 ≤ bound_step_1 G := by unfold bound_step_1; omega
  have sym : ∀ {m a}, m.Monic → Φ.lift_finsupp_to_mvpolynomial.F G m → Φ.lift_finsupp_to_mvpolynomial.F (bound_step_1 G) a → Φ.F (bound_step_2 G) (discr_of_monic m a) ∧
      Φ.lift_finsupp_to_mvpolynomial.F (aux_bound_two (bound_step_1 G)) (charpoly_of_monic m a) ∧ ∀ k, Φ.F (bound_step_2 G) ((charpoly_of_monic m a).coeff k) := fun hm h₁ h₂ =>
    have := discr_charpoly_valuation_bound Φ hm (up h₁ (by omega)) h₂
    ⟨Φ.mono this.1 (by unfold bound_step_2; omega), this.2, fun k => Φ.mono (this.2.2 k) (by unfold bound_step_2; omega)⟩
  have cp : ∀ i, Φ.lift_finsupp_to_mvpolynomial.F (aux_bound_two G) (charpoly_of_component 𝒞 i) := fun i => (discr_charpoly_valuation_bound Φ (h_convolution_2 i) (h_substitution_preserves i) (h_sigma_mem_w i)).2
  have coeff_in_f : ∀ i k, Φ.F (bound_step_2 G) ((charpoly_of_component 𝒞 i).coeff k) := fun i =>
    (sym (h_convolution_2 i) (h_substitution_preserves i) (up (h_sigma_mem_w i) (by omega))).2.2
  have specialized_dimension : ∀ i, Φ.lift_finsupp_to_mvpolynomial.F (bound_step_1 G) (derivative_comp_charpoly 𝒞 i) := fun i =>
    up (Φ.filter_comp (Φ.filter_derivative (cp i)) (h_sigma_mem_w i)) (by unfold bound_step_1; omega)
  have valuation_height_framework : G ≤ bound_step_2 G := Nat.le_add_left _ _
  have fac : ∀ i, Φ.F (bound_step_2 G) (discriminant_factor_list 𝒞 k₂ i) := by
    rintro (i | ⟨j, i⟩)
    · fin_cases i
      exacts [Φ.mono h_remaining_11 valuation_height_framework, Φ.mono h_val_vp valuation_height_framework, Φ.mono sβ valuation_height_framework, (sym hW sigma_mem_W_iff (up (Φ.filter_derivative sigma_mem_W_iff) transfer_structure_congruence)).2.2 0,
        (sym hW sigma_mem_W_iff (up (Φ.lift_finsupp_to_mvpolynomial.pow pointwise_eq_of_set_family (by omega : k₂ ≤ G)) (by unfold bound_step_1; omega))).1]
    · fin_cases j
      exacts [(sym (h_convolution_2 i) (h_substitution_preserves i) (up (Φ.filter_derivative (h_substitution_preserves i)) transfer_structure_congruence)).2.2 0, (sym (h_convolution_2 i) (h_substitution_preserves i) (specialized_dimension i)).2.2 0,
        (sym (h_convolution_2 i) (h_substitution_preserves i) (up (h_mem_7 i) (by omega))).2.2 0]
  have card : Fintype.card (Fin 5 ⊕ Fin 3 × ζ) ≤ 5 + 3 * G := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hD : Φ.F (bound_step_3 G) (key_element 𝒞 k₂) := discriminant_eq_product_of_factors 𝒞 k₂ ▸ Φ.finset_prod_x _ _ card fun i _ => fac i
  refine ⟨hD, ?_⟩
  have inv : ∀ i, (Φ.adjoin_inverse_eval hD).F 1 (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ (discriminant_factor_list 𝒞 k₂ i)) := fun i =>
    Φ.away_filter_inverse hD ((discriminant_eq_product_of_factors 𝒞 k₂).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm)
      (Φ.finset_prod_x _ _ ((Finset.card_le_univ _).trans card) fun j _ => fac j)
  have mp := fun {a q} => Φ.away_filter_poly_map (a := a) (q := q) hD
  have int_matrix_to_complex_matrix := fun {a x} => Φ.away_filter_algebraMap (a := a) (x := x) hD
  generalize Φ.adjoin_inverse_eval hD = Ψ at inv mp int_matrix_to_complex_matrix ⊢
  have reflection_fixes_v : ∀ i {a}, Φ.lift_finsupp_to_mvpolynomial.F (bound_step_1 G) a → Ψ.F 1 (inverse_in_localization_taylor_remainder_coprime 𝒞 k₂ ((charpoly_of_monic (𝒞.substitution_preserves_property i) a).coeff 0)) →
      Ψ.lift_finsupp_to_mvpolynomial.F (bound_step_4 G + bound_step_4 G * G + bound_step_4 G)
        ((pseudo_division_poly 𝒞 k₂ (𝒞.substitution_preserves_property i) a).comp ((𝒞.sc_nnreal i).map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂)))) := fun i _ ha hi =>
    Ψ.filter_comp (Ψ.lift_finsupp_to_mvpolynomial.mul (Ψ.filter_comp_of_filter (Ψ.neg hi))
      (Ψ.filter_comp (Ψ.filter_divX (mp (sym (h_convolution_2 i) (h_substitution_preserves i) ha).2.1)) (mp ha))) (mp (coeff_true_branch i))
  have indexed_scalar_family : ∀ j, Ψ.lift_finsupp_to_mvpolynomial.F (bound_step_5 G) (case_poly_family 𝒞 k₂ k₁ j) := fun j => by
    refine Ψ.lift_finsupp_to_mvpolynomial.mul (mp pointwise_eq_of_set_family) ?_
    rcases j with j | l | ⟨j, i⟩
    · fin_cases j
      · exact Ψ.lift_finsupp_to_mvpolynomial.one' _
      · exact Ψ.lift_finsupp_to_mvpolynomial.mono (Ψ.filter_comp_of_filter (int_matrix_to_complex_matrix h_val_vp)) (by omega)
      · exact Ψ.lift_finsupp_to_mvpolynomial.mono (Ψ.lift_finsupp_to_mvpolynomial.mul (Ψ.filter_comp_of_filter (Ψ.mul (Ψ.mul (inv (.inl 2)) (Ψ.pow (inv (.inl 1)) le_rfl)) (inv (.inl 0))))
          (mp h_be)) (by omega)
    · exact Ψ.lift_finsupp_to_mvpolynomial.mono (Ψ.lift_finsupp_to_mvpolynomial.mul (Ψ.filter_comp_of_filter (inv (.inl 0))) (mp (cross_term_matrix l))) (by omega)
    · fin_cases j
      · exact Ψ.lift_finsupp_to_mvpolynomial.mono (mp (Φ.filter_comp (h_sigma_mem_w i) (coeff_true_branch i))) (by omega)
      · exact Ψ.lift_finsupp_to_mvpolynomial.mono (Ψ.lift_finsupp_to_mvpolynomial.mul (Ψ.filter_comp_of_filter (int_matrix_to_complex_matrix h_val_vp)) (reflection_fixes_v i (specialized_dimension i) (inv (.inr (1, i))))) (by omega)
      · exact Ψ.lift_finsupp_to_mvpolynomial.mono (Ψ.lift_finsupp_to_mvpolynomial.mul (Ψ.filter_comp_of_filter (int_matrix_to_complex_matrix h_val_vp)) (Ψ.lift_finsupp_to_mvpolynomial.mul (reflection_fixes_v i (up (h_mem_7 i) (by omega)) (inv (.inr (2, i))))
          (reflection_fixes_v i (specialized_dimension i) (inv (.inr (1, i)))))) (by omega)
  have lagrange_basis_polynomial_lagrange_interp_polynomials : ∀ i {u a} k, Ψ.F 1 u → Φ.lift_finsupp_to_mvpolynomial.F (G + G) a → Ψ.F (bound_step_7 G) (tail_sum_localized_def 𝒞 k₂ i u a k) := fun i u a k hu ha => by
    refine Ψ.mono (Ψ.max_coeff_sum_le (a := bound_step_2 G + (1 + bound_step_2 G)) (c := aux_bound_two G) _ _
      ((Finset.card_range _).trans_le (Nat.succ_le_succ (cp i).1)) fun j hj => ?_) (by unfold bound_step_7; omega)
    have hj' : j - 1 - k ≤ aux_bound_two G := by
      have := (cp i).1
      have := Finset.mem_range.1 hj
      omega
    split_ifs
    · exact Ψ.mul (int_matrix_to_complex_matrix (coeff_in_f i j)) (Ψ.mul hu (int_matrix_to_complex_matrix (sym (h_convolution_2 i) (h_substitution_preserves i)
        (up (Φ.lift_finsupp_to_mvpolynomial.mul ha (Φ.lift_finsupp_to_mvpolynomial.pow (h_sigma_mem_w i) hj')) (by unfold bound_step_1; omega))).1))
    · exact Ψ.zero_2 _
  have threshold_max_approximation_framework : Ψ.lift_finsupp_to_mvpolynomial.F (bound_step_6 G) (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime 𝒞 k₂))) := Ψ.lift_finsupp_to_mvpolynomial.mono (mp sigma_mem_W_iff) (Nat.le_add_left _ _)
  rintro (_ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨i, k⟩ | ⟨j, k⟩ | μ)
  · exact Ψ.mono (Ψ.mul (int_matrix_to_complex_matrix h_val_vp) (inv (.inl 4))) (by unfold bound_step_7; omega)
  · exact Ψ.mono (int_matrix_to_complex_matrix (coeff_in_f i k)) (by unfold bound_step_7; omega)
  · exact lagrange_basis_polynomial_lagrange_interp_polynomials i k (Ψ.one' 1) (Φ.lift_finsupp_to_mvpolynomial.mono (h_mem_7 i) (Nat.le_add_left _ _))
  · exact lagrange_basis_polynomial_lagrange_interp_polynomials i k (inv (.inl 0)) (Φ.lift_finsupp_to_mvpolynomial.mul (h_mem_7 i) (h_admissibility i))
  · exact Ψ.mono ((discr_charpoly_valuation_bound Ψ (hW.map _) threshold_max_approximation_framework (Ψ.lift_finsupp_to_mvpolynomial.mono (indexed_scalar_family j) (by unfold bound_step_6; omega))).2.2 k) (by unfold bound_step_7; omega)
  · refine Ψ.mono (discr_charpoly_valuation_bound Ψ (hW.map _) threshold_max_approximation_framework (Ψ.lift_finsupp_to_mvpolynomial.mono (Ψ.lift_finsupp_to_mvpolynomial.finset_prod_x (c := 3 + 4 * G) _ _ ?_ fun j _ =>
      Ψ.lift_finsupp_to_mvpolynomial.pow (indexed_scalar_family j) ((μ j).2.le.trans sigma_mem_W_iff.1)) (by unfold bound_step_6; omega))).1 (by unfold bound_step_7; omega)
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

theorem euler_system_uniform_bound : monic_polynomial_factorization_bound final_degree_bound_discriminant_charpoly_lift := by
  classical
  rintro ι η ζ _ _ 𝒞 k₁ k₂ G hW h_convolution_2 hG ⟨⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩, ⟨main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, e6_weight_finset⟩, e7_weight_finset, h_combined_bound⟩
  obtain ⟨hD, hb⟩ := discriminant_degree_bound_main (mv_polynomial_total_degree_filter ι) 𝒞 hW h_convolution_2 hG s1 s2 main_theorem_chain_2_main_implication_chains (mv_poly_locally_global_degree_bound main_theorem_chain_3_main_implication_chains) (mv_poly_locally_global_degree_bound hypotheses_implication_chain) (mv_poly_locally_global_degree_bound e6_weight_finset)
    (fun j => mv_poly_locally_global_degree_bound (e7_weight_finset j)) (fun i => mv_poly_locally_global_degree_bound (h_combined_bound i).1) (fun i => mv_poly_locally_global_degree_bound (h_combined_bound i).2.1)
    (fun i => mv_poly_locally_global_degree_bound (h_combined_bound i).2.2.1) (fun i => mv_poly_locally_global_degree_bound (h_combined_bound i).2.2.2.1) fun i => mv_poly_locally_global_degree_bound (h_combined_bound i).2.2.2.2
  choose b hs hb using hb
  let ε := (Fintype.equivFin (coefficient_index_type_taylor_remainder_coprime η ζ (∑ i, (𝒞.substitution_preserves_property i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨key_element 𝒞 k₂, _, bound_step_7 G, b ∘ ε, fun R _ _ χ => ⟨unit_implies_separable hW h_convolution_2 χ, fun A E _ _ _ S =>
    ⟨key_element_nonzero hW h_convolution_2 S, fun hu => ?_⟩⟩, ?_, by unfold final_degree_bound_discriminant_charpoly_lift; omega,
    (mv_polynomial_total_degree_filter ι).mono hD (by unfold final_degree_bound_discriminant_charpoly_lift; omega), fun a => (mv_polynomial_total_degree_filter ι).mono (hs _) (by unfold final_degree_bound_discriminant_charpoly_lift; omega)⟩
  · have hφ := IsLocalization.Away.lift_comp (S := away_localization_taylor_remainder_coprime 𝒞 k₂) (key_element 𝒞 k₂) hu
    refine ⟨_, (fun x => IsLocalization.Away.lift (key_element 𝒞 k₂) hu (resultant_coefficient_map_taylor_remainder_coprime 𝒞 k₂ k₁ x)) ∘ ε, constructed_poly_is_in_ideal k₁ hφ S,
      constructed_poly_property k₁ hφ hW h_convolution_2 S, fun a => ?_, (ε.surjective.range_comp _).trans (range_phi_equals k₁ hφ hW h_convolution_2 S)⟩
    rw [Function.comp_apply, Function.comp_apply, ← phi_agrees_with_chi hφ (b (ε a)), ← hb, map_mul,
      phi_agrees_with_chi hφ, map_pow]
  · have d1 : ∑ i, (𝒞.substitution_preserves_property i).natDegree ≤ G * G :=
      (Finset.sum_le_card_nsmul _ _ G fun i _ => (h_combined_bound i).2.1.1).trans (Nat.mul_le_mul_right G (by rw [Finset.card_univ]; omega))
    have c1 : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 4 * G := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      omega
    have h1 := Nat.mul_le_mul (by omega : Fintype.card ζ ≤ G) (Nat.add_le_add_right d1 2)
    have h2 := Nat.mul_le_mul c1 (Nat.add_le_add_right main_theorem_chain_3_main_implication_chains.1 2)
    have h3 := (Nat.pow_le_pow_left (main_theorem_chain_3_main_implication_chains.1.trans G.le_succ) _).trans (Nat.pow_le_pow_right G.succ_pos c1)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit, final_degree_bound_discriminant_charpoly_lift]
    rw [Nat.succ_eq_add_one] at h3
    omega

end bounded_height_framework.height_bound_implications.Loc.discriminant_charpoly_lift
