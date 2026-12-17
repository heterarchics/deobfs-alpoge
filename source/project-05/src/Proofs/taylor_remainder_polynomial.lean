module
public import Proofs.local_galois_implications

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.taylor_remainder_coprime
open Polynomial

section Lagrange
variable {R : Type*} [CommRing R]

def taylor_remainder_sum (n : ℕ) (G : R[X]) (c : R) : R[X] :=
  ∑ j ∈ Finset.range n, C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i)

theorem taylor_remainder_identity {n : ℕ} {G : R[X]} (hn : G.natDegree < n) (c : R) :
    (X - C c) * taylor_remainder_sum n G c = G - C (G.eval c) := by
  have h1 := G.as_sum_range' n hn
  have h2 := eval_eq_sum_range' hn c
  unfold taylor_remainder_sum
  rw [Finset.mul_sum]
  calc ∑ j ∈ Finset.range n, (X - C c) * (C (G.coeff j) * ∑ i ∈ Finset.range j, X ^ i * C c ^ (j - 1 - i))
      = ∑ j ∈ Finset.range n, (monomial j (G.coeff j) - C (G.coeff j * c ^ j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have := geom_sum₂_mul (X : R[X]) (C c) j
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        linear_combination C (G.coeff j) * this
    _ = G - C (G.eval c) := by
        rw [Finset.sum_sub_distrib, ← h1, h2, map_sum]

theorem taylor_remainder_coeff_formula (n : ℕ) (G : R[X]) (c : R) (k : ℕ) :
    (taylor_remainder_sum n G c).coeff k = ∑ j ∈ Finset.range n, if k < j then G.coeff j * c ^ (j - 1 - k) else 0 := by
  unfold taylor_remainder_sum
  rw [finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ i, (X ^ i * C c ^ (j - 1 - i) : R[X]).coeff k = if k = i then c ^ (j - 1 - i) else 0 := by
    intro i
    rw [← C_pow, mul_comm, coeff_C_mul_X_pow]
  rw [coeff_C_mul, finset_sum_coeff]
  simp only [h, Finset.sum_ite_eq, Finset.mem_range, mul_ite, mul_zero]

theorem product_divide_by_factor [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c : E → R)
    (σ : E) {n : ℕ} (hn : (∏ τ, (X - C (c τ))).natDegree < n) :
    ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = taylor_remainder_sum n (∏ τ, (X - C (c τ))) (c σ) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (c σ))
  rw [Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), taylor_remainder_identity hn, eval_prod,
    Finset.prod_eq_zero (f := fun τ => eval (c σ) (X - C (c τ))) (Finset.mem_univ σ) (by simp), C_0, sub_zero]

theorem weighted_partial_product_coeff [IsDomain R] {E : Type*} [Fintype E] [DecidableEq E] (c a : E → R) {n : ℕ}
    (hn : (∏ τ, (X - C (c τ))).natDegree < n) (k : ℕ) :
    (∑ σ, C (a σ) * ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ))).coeff k =
      ∑ j ∈ Finset.range n,
        if k < j then (∏ τ, (X - C (c τ))).coeff j * ∑ σ, a σ * c σ ^ (j - 1 - k) else 0 := by
  have hq : ∀ σ, ∏ τ ∈ Finset.univ.erase σ, (X - C (c τ)) = taylor_remainder_sum n (∏ τ, (X - C (c τ))) (c σ) :=
    fun σ => product_divide_by_factor c σ hn
  simp only [finset_sum_coeff, coeff_C_mul, hq, taylor_remainder_coeff_formula, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte]
    exact Finset.sum_congr rfl fun σ _ => by ring
  · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]

theorem derivative_product_eval_at_root {E : Type*} [Fintype E] [DecidableEq E] (c : E → R) (σ : E) :
    (derivative (∏ τ, (X - C (c τ)))).eval (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← Finset.mul_prod_erase _ (fun τ => X - C (c τ)) (Finset.mem_univ σ), derivative_mul]
  simp [eval_prod]

theorem divx_comp_eval_identity {S : Type*} [CommRing S] (φ : R →+* S) (g a : R[X]) {u : R}
    (hu : u * g.coeff 0 = 1) {x : S} (hx : g.eval₂ φ (a.eval₂ φ x) = 0) :
    (C (-u) * (divX g).comp a).eval₂ φ x * a.eval₂ φ x = 1 := by
  have h := congrArg (eval₂ φ (a.eval₂ φ x)) (divX_mul_X_add g)
  rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, hx] at h
  have hu' : φ u * φ (g.coeff 0) = 1 := by rw [← map_mul, hu, map_one]
  rw [eval₂_mul, eval₂_C, eval₂_comp, map_neg]
  linear_combination (-φ u) * h + hu'

theorem coeff_beyond_degree_vanishes {P : R[X]} {d : ℕ} (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = P.coeff (min k (d + 1)) := by
  rcases le_or_gt k (d + 1) with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk.le, coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

end Lagrange

theorem derivative_eval_mapped_split_poly {B S E : Type*} [CommRing B] [CommRing S] [Fintype E] [DecidableEq E]
    (χ : B →+* S) {G : B[X]} {c : E → S} (hG : G.map χ = ∏ τ, (X - C (c τ))) (σ : E) :
    (derivative G).eval₂ χ (c σ) = ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) := by
  rw [← eval_map, ← derivative_map, hG, derivative_product_eval_at_root]

theorem distinct_roots_product_nonzero {S E : Type*} [CommRing S] [IsDomain S] [Fintype E] [DecidableEq E] {c : E → S}
    (hc : Function.Injective c) (σ : E) : ∏ τ ∈ Finset.univ.erase σ, (c σ - c τ) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hτ => sub_ne_zero.2 (hc.ne (Finset.ne_of_mem_erase hτ).symm)

theorem constant_term_nonzero_for_split_poly {B S ι : Type*} [CommRing B] [CommRing S] [IsDomain S] [Fintype ι] (χ : B →+* S)
    {g : B[X]} {r : ι → S} (hg : g.map χ = ∏ i, (X - C (r i))) (hr : ∀ i, r i ≠ 0) : χ (g.coeff 0) ≠ 0 := by
  rw [← coeff_map, hg, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hr i

section section_scope_9
variable (hS : local_factorization_property_local_embedding_approximation_2) {B : Type} [CommRing B]

open Classical in
def discr_of_monic (m a : B[X]) : B := if hm : m.Monic then (hS B m a hm).choose else 0

open Classical in
def charpoly_of_monic (m a : B[X]) : B[X] := if hm : m.Monic then (hS B m a hm).choose_spec.choose else 0

theorem discr_charpoly_split_eval {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] [IsDomain R] (χ : B →+* R)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) :
    χ (discr_of_monic hS m a) = ∑ i, a.eval₂ χ (ρ i) ∧ (charpoly_of_monic hS m a).map χ = ∏ i, (X - C (a.eval₂ χ (ρ i))) := by
  unfold discr_of_monic charpoly_of_monic
  rw [dif_pos hm, dif_pos hm]
  exact (hS B m a hm).choose_spec.choose_spec.2.1 R χ ι ρ hρ hm'

theorem coprime_from_unit_constant_term {m : B[X]} (hm : m.Monic) (a : B[X]) {R : Type} [CommRing R] (χ : B →+* R)
    (h : IsUnit (χ ((charpoly_of_monic hS m a).coeff 0))) : IsCoprime (m.map χ) (a.map χ) := by
  unfold charpoly_of_monic at h
  rw [dif_pos hm] at h
  exact (hS B m a hm).choose_spec.choose_spec.2.2 R χ h

end section_scope_9

section construction_data_structure_matrix_quadratic_forms
variable (hS : local_factorization_property_local_embedding_approximation_2) {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : local_data_structure_local_embedding_approximation_2 B η ζ)

def charpoly_of_component (i : ζ) : B[X] := charpoly_of_monic hS (𝒞.substitution_preserves_property i) (𝒞.θ i)

def derivative_comp_charpoly (i : ζ) : B[X] := (derivative (charpoly_of_component hS 𝒞 i)).comp (𝒞.θ i)

variable (k₂ : ℕ)

def key_element : B :=
  𝒞.D * 𝒞.vp * 𝒞.β * (charpoly_of_monic hS 𝒞.W (derivative 𝒞.W)).coeff 0 *
    (∏ i, (charpoly_of_monic hS (𝒞.substitution_preserves_property i) (derivative (𝒞.substitution_preserves_property i))).coeff 0) *
    (∏ i, (charpoly_of_monic hS (𝒞.substitution_preserves_property i) (derivative_comp_charpoly hS 𝒞 i)).coeff 0) *
    (∏ i, (charpoly_of_monic hS (𝒞.substitution_preserves_property i) (𝒞.e' i)).coeff 0) * discr_of_monic hS 𝒞.W (𝒞.e ^ k₂)

theorem key_element_divisibility :
    𝒞.D ∣ key_element hS 𝒞 k₂ ∧ 𝒞.vp ∣ key_element hS 𝒞 k₂ ∧ 𝒞.β ∣ key_element hS 𝒞 k₂ ∧
      (charpoly_of_monic hS 𝒞.W (derivative 𝒞.W)).coeff 0 ∣ key_element hS 𝒞 k₂ ∧
      (∀ i, (charpoly_of_monic hS (𝒞.substitution_preserves_property i) (derivative (𝒞.substitution_preserves_property i))).coeff 0 ∣ key_element hS 𝒞 k₂) ∧
      (∀ i, (charpoly_of_monic hS (𝒞.substitution_preserves_property i) (derivative_comp_charpoly hS 𝒞 i)).coeff 0 ∣ key_element hS 𝒞 k₂) ∧
      (∀ i, (charpoly_of_monic hS (𝒞.substitution_preserves_property i) (𝒞.e' i)).coeff 0 ∣ key_element hS 𝒞 k₂) ∧
      discr_of_monic hS 𝒞.W (𝒞.e ^ k₂) ∣ key_element hS 𝒞 k₂ := by
  unfold key_element
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, dvd_mul_left _ _⟩
  · exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _
  · exact ((((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _).mul_right _
  · exact (((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _).mul_right _
  · exact ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _).mul_right _

variable {hS 𝒞 k₂} in
theorem unit_implies_separable (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {R : Type} [CommRing R] (χ : B →+* R)
    (hu : IsUnit (χ (key_element hS 𝒞 k₂))) :
    IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.substitution_preserves_property i).map χ).Separable := by
  obtain ⟨h1, h2, -, h4, h5, -, -, -⟩ := key_element_divisibility hS 𝒞 k₂
  have hd : ∀ x, x ∣ key_element hS 𝒞 k₂ → IsUnit (χ x) := fun x hx => isUnit_of_dvd_unit (map_dvd χ hx) hu
  refine ⟨hd _ h1, hd _ h2, ?_, fun i => ?_⟩
  · rw [separable_def, derivative_map]
    exact coprime_from_unit_constant_term hS hW _ χ (hd _ h4)
  · rw [separable_def, derivative_map]
    exact coprime_from_unit_constant_term hS (h_convolution_2 i) _ χ (hd _ (h5 i))

variable {hS 𝒞 k₂} in
theorem key_element_nonzero (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {R : Type} [CommRing R] [IsDomain R]
    {χ : B →+* R} {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (hg : S.span_relation_weighted_sum_generators k₂) : χ (key_element hS 𝒞 k₂) ≠ 0 := by
  classical
  obtain ⟨diff_times_count, weighted_support_sup, h_decay_bound, small_power_threshold, ge, small_power_threshold_2⟩ := hg
  have h4 : χ ((charpoly_of_monic hS 𝒞.W (derivative 𝒞.W)).coeff 0) ≠ 0 :=
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval hS hW _ χ S.inj.1 S.transfer_solution.1).2 fun a => by
      rw [derivative_eval_mapped_split_poly χ S.transfer_solution.1 a]
      exact distinct_roots_product_nonzero S.inj.1 a
  have h5 : ∀ i, χ ((charpoly_of_monic hS (𝒞.substitution_preserves_property i) (derivative (𝒞.substitution_preserves_property i))).coeff 0) ≠ 0 := fun i =>
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval hS (h_convolution_2 i) _ χ (S.inj.2 i) (S.transfer_solution.2 i)).2 fun σ => by
      rw [derivative_eval_mapped_split_poly χ (S.transfer_solution.2 i) σ]
      exact distinct_roots_product_nonzero (S.inj.2 i) σ
  have reduction_coordinate_height_dichotomy : ∀ i, χ ((charpoly_of_monic hS (𝒞.substitution_preserves_property i) (derivative_comp_charpoly hS 𝒞 i)).coeff 0) ≠ 0 := fun i =>
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval hS (h_convolution_2 i) _ χ (S.inj.2 i) (S.transfer_solution.2 i)).2 fun σ => by
      have hd := derivative_eval_mapped_split_poly χ (discr_charpoly_split_eval hS (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2 σ
      rw [derivative_comp_charpoly, eval₂_comp]
      exact hd ▸ distinct_roots_product_nonzero (small_power_threshold i) σ
  have h7 : ∀ i, χ ((charpoly_of_monic hS (𝒞.substitution_preserves_property i) (𝒞.e' i)).coeff 0) ≠ 0 := fun i =>
    constant_term_nonzero_for_split_poly χ (discr_charpoly_split_eval hS (h_convolution_2 i) _ χ (S.inj.2 i) (S.transfer_solution.2 i)).2 (ge i)
  have z_sub_x_ne_zero : χ (discr_of_monic hS 𝒞.W (𝒞.e ^ k₂)) ≠ 0 := by
    rw [(discr_charpoly_split_eval hS hW _ χ S.inj.1 S.transfer_solution.1).1]
    simpa only [eval₂_pow] using small_power_threshold_2
  simp only [key_element, map_mul, map_prod]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero diff_times_count weighted_support_sup) h_decay_bound) h4)
    (Finset.prod_ne_zero_iff.2 fun i _ => h5 i)) (Finset.prod_ne_zero_iff.2 fun i _ => reduction_coordinate_height_dichotomy i))
    (Finset.prod_ne_zero_iff.2 fun i _ => h7 i)) z_sub_x_ne_zero

abbrev away_localization_taylor_remainder_coprime : Type := Localization.Away (key_element hS 𝒞 k₂)

def inverse_in_localization_taylor_remainder_coprime (x : B) : away_localization_taylor_remainder_coprime hS 𝒞 k₂ := Ring.inverse (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) x)

def pseudo_division_poly (m a : B[X]) : (away_localization_taylor_remainder_coprime hS 𝒞 k₂)[X] :=
  C (-inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ ((charpoly_of_monic hS m a).coeff 0)) *
    (divX ((charpoly_of_monic hS m a).map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂)))).comp (a.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂)))

variable (k₁ : ℕ)

def case_poly_family (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) : (away_localization_taylor_remainder_coprime hS 𝒞 k₂)[X] :=
  𝒞.e.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂)) *
    j.elim
      ![1, C (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) 𝒞.vp),
        C (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.β * inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) *
          𝒞.be.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))]
      (Sum.elim (fun l => C (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) * (𝒞.y l).map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))) fun v =>
        ![((𝒞.θ v.2).comp (𝒞.sc_nnreal v.2)).map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂)),
          C (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) 𝒞.vp) *
            (pseudo_division_poly hS 𝒞 k₂ (𝒞.substitution_preserves_property v.2) (derivative_comp_charpoly hS 𝒞 v.2)).comp
              ((𝒞.sc_nnreal v.2).map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))),
          C (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) 𝒞.vp) *
            ((pseudo_division_poly hS 𝒞 k₂ (𝒞.substitution_preserves_property v.2) (𝒞.e' v.2)).comp ((𝒞.sc_nnreal v.2).map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))) *
              (pseudo_division_poly hS 𝒞 k₂ (𝒞.substitution_preserves_property v.2) (derivative_comp_charpoly hS 𝒞 v.2)).comp
                ((𝒞.sc_nnreal v.2).map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))))] v.1)

def localized_solution_data_construction {R : Type} [CommRing R] {χ : B →+* R} (φ : away_localization_taylor_remainder_coprime hS 𝒞 k₂ →+* R) {A : Type} {E : ζ → Type}
    [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) : local_data_structure_local_embedding_approximation_3 R η ζ A E where
  s := S.s
  sc_nnreal i σ := (𝒞.θ i).eval₂ χ (S.ρ i σ)
  ep' i σ := (𝒞.e' i).eval₂ χ (S.ρ i σ)
  z i σ := φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) * (𝒞.off_diagonal_block i).eval₂ χ (S.ρ i σ)
  case_2 a := 𝒞.e.eval₂ χ (S.Θ a)
  be a := φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  rational_units_to_U_map a := φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.β * inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.vp ^ (k₁ + 1) * inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)
  y j a := φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) * (𝒞.y j).eval₂ χ (S.Θ a)
  ia i a := χ 𝒞.vp * (pseudo_division_poly hS 𝒞 k₂ (𝒞.substitution_preserves_property i) (derivative_comp_charpoly hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a))
  ib i a := χ 𝒞.vp * ((pseudo_division_poly hS 𝒞 k₂ (𝒞.substitution_preserves_property i) (𝒞.e' i)).eval₂ φ (S.ρ i (S.s i a)) *
    (pseudo_division_poly hS 𝒞 k₂ (𝒞.substitution_preserves_property i) (derivative_comp_charpoly hS 𝒞 i)).eval₂ φ (S.ρ i (S.s i a)))
  vp := χ 𝒞.vp
  β := χ 𝒞.β
  fin_function_fin_equiv_combinatorics := χ 𝒞.vp * φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ (discr_of_monic hS 𝒞.W (𝒞.e ^ k₂)))

abbrev coefficient_index_type_taylor_remainder_coprime (η ζ : Type) (d e : ℕ) : Type :=
  Unit ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ (ζ × Fin (d + 2)) ⊕ ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) × Fin (e + 2)) ⊕
    ((Fin 3 ⊕ η ⊕ Fin 3 × ζ) → Fin e)

def tail_sum_localized_def (i : ζ) (u : away_localization_taylor_remainder_coprime hS 𝒞 k₂) (a : B[X]) (k : ℕ) : away_localization_taylor_remainder_coprime hS 𝒞 k₂ :=
  ∑ j ∈ Finset.range ((charpoly_of_component hS 𝒞 i).natDegree + 1),
    if k < j then algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) ((charpoly_of_component hS 𝒞 i).coeff j) *
      (u * algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) (discr_of_monic hS (𝒞.substitution_preserves_property i) (a * 𝒞.θ i ^ (j - 1 - k)))) else 0

def resultant_coefficient_map_taylor_remainder_coprime : coefficient_index_type_taylor_remainder_coprime η ζ (∑ i, (𝒞.substitution_preserves_property i).natDegree) 𝒞.W.natDegree → away_localization_taylor_remainder_coprime hS 𝒞 k₂ :=
  Sum.elim (fun _ => algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) 𝒞.vp * inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ (discr_of_monic hS 𝒞.W (𝒞.e ^ k₂))) <|
  Sum.elim (fun x => algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) ((charpoly_of_component hS 𝒞 x.1).coeff x.2)) <|
  Sum.elim (fun x => tail_sum_localized_def hS 𝒞 k₂ x.1 1 (𝒞.e' x.1) x.2) <|
  Sum.elim (fun x => tail_sum_localized_def hS 𝒞 k₂ x.1 (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) (𝒞.e' x.1 * 𝒞.off_diagonal_block x.1) x.2) <|
  Sum.elim (fun x => (charpoly_of_monic hS (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))) (case_poly_family hS 𝒞 k₂ k₁ x.1)).coeff x.2)
    fun μ => discr_of_monic hS (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))) (∏ j, case_poly_family hS 𝒞 k₂ k₁ j ^ (μ j : ℕ))

section Point
variable {hS 𝒞 k₂} {R : Type} [CommRing R] [IsDomain R] {χ : B →+* R} {φ : away_localization_taylor_remainder_coprime hS 𝒞 k₂ →+* R}
  (hφ : φ.comp (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂)) = χ)
include hφ

theorem phi_agrees_with_chi (x : B) : φ (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) x) = χ x := by
  rw [← hφ, RingHom.comp_apply]

theorem inverse_times_chi_is_one {x : B} (hx : x ∣ key_element hS 𝒞 k₂) : φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ x) * χ x = 1 := by
  have hu : IsUnit (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) x) :=
    isUnit_of_dvd_unit (map_dvd _ hx) (IsLocalization.Away.algebraMap_isUnit _)
  rw [← phi_agrees_with_chi hφ, ← map_mul, inverse_in_localization_taylor_remainder_coprime, Ring.inverse_mul_cancel _ hu, map_one]

theorem resultant_eval_unit {m : B[X]} (hm : m.Monic) (a : B[X]) (hd : (charpoly_of_monic hS m a).coeff 0 ∣ key_element hS 𝒞 k₂)
    {ι : Type} [Fintype ι] {ρ : ι → R} (hρ : Function.Injective ρ) (hm' : m.map χ = ∏ i, (X - C (ρ i))) (σ : ι) :
    (pseudo_division_poly hS 𝒞 k₂ m a).eval₂ φ (ρ σ) * a.eval₂ χ (ρ σ) = 1 := by
  have hx : IsUnit (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) ((charpoly_of_monic hS m a).coeff 0)) :=
    isUnit_of_dvd_unit (map_dvd _ hd) (IsLocalization.Away.algebraMap_isUnit _)
  have hz : eval₂ χ (a.eval₂ χ (ρ σ)) (charpoly_of_monic hS m a) = 0 := by
    rw [← eval_map, (discr_charpoly_split_eval hS hm a χ hρ hm').2, eval_prod]
    exact Finset.prod_eq_zero (f := fun τ => eval (a.eval₂ χ (ρ σ)) (X - C (a.eval₂ χ (ρ τ))))
      (Finset.mem_univ σ) (by simp)
  have key := divx_comp_eval_identity φ ((charpoly_of_monic hS m a).map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂)))
    (a.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))) (u := inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ ((charpoly_of_monic hS m a).coeff 0))
    (by rw [coeff_map, inverse_in_localization_taylor_remainder_coprime, Ring.inverse_mul_cancel _ hx]) (x := ρ σ)
    (by rw [eval₂_map, eval₂_map, hφ, hz])
  rw [eval₂_map, hφ] at key
  exact key


theorem constructed_poly_is_in_ideal {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) :
    S.tendsto_cubic_bound (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S) := by
  have hD := inverse_times_chi_is_one hφ (key_element_divisibility hS 𝒞 k₂).1
  refine ⟨rfl, rfl, rfl, fun i σ => ⟨rfl, rfl, ?_⟩, fun a => ⟨rfl, ?_, fun j => ?_⟩⟩ <;>
    simp only [localized_solution_data_construction] <;> rw [← mul_assoc, mul_comm (χ 𝒞.D), hD, one_mul]

theorem lifted_g_prime_identity (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (i : ζ) (σ : E i) :
    (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).g' i σ = (derivative_comp_charpoly hS 𝒞 i).eval₂ χ (S.ρ i σ) := by
  have hd := derivative_eval_mapped_split_poly χ (discr_charpoly_split_eval hS (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2 σ
  rw [derivative_comp_charpoly, eval₂_comp]
  exact hd.symm

theorem constructed_poly_property (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) : (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).valid_encoding_structure_conditional_midpoint_protocol k₁ k₂ := by
  obtain ⟨hD, boolean_component_weight, hβ, -, -, hθ, he, pred_trace⟩ := key_element_divisibility hS 𝒞 k₂
  have hD' := inverse_times_chi_is_one hφ hD
  have hv' := inverse_times_chi_is_one hφ boolean_component_weight
  have hβ' := inverse_times_chi_is_one hφ hβ
  have h_trace_eq_rank := inverse_times_chi_is_one hφ pred_trace
  have h_val_lt_one_4 : (φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1) = 1 := by rw [hv', one_pow]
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
    linear_combination (φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a) *
      (φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.vp) * χ 𝒞.vp) ^ (k₁ + 1)) * hβ' + (φ (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) * 𝒞.be.eval₂ χ (S.Θ a)) * h_val_lt_one_4
  · have hs : ∑ a, (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).case_2 a ^ k₂ = χ (discr_of_monic hS 𝒞.W (𝒞.e ^ k₂)) := by
      rw [(discr_charpoly_split_eval hS hW _ χ S.inj.1 S.transfer_solution.1).1]
      simp only [localized_solution_data_construction, eval₂_pow]
    rw [hs]
    exact ceiling_quotient_formula h_trace_eq_rank

theorem lifted_identity {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E)
    (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).indexed_scalar_family j a = (case_poly_family hS 𝒞 k₂ k₁ j).eval₂ φ (S.Θ a) := by
  have h' := phi_agrees_with_chi hφ
  rcases j with f | l | ⟨f, i⟩
  · fin_cases f <;>
      simp [local_data_structure_local_embedding_approximation_3.indexed_scalar_family, case_poly_family, localized_solution_data_construction, eval₂_map, eval₂_mul, eval₂_pow, eval₂_C, hφ, h', -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] <;> ring
  · simp [local_data_structure_local_embedding_approximation_3.indexed_scalar_family, case_poly_family, localized_solution_data_construction, eval₂_map, hφ, h']
  · fin_cases f <;> simp [local_data_structure_local_embedding_approximation_3.indexed_scalar_family, case_poly_family, localized_solution_data_construction, eval₂_map, eval₂_comp, hφ, h', S.sc_nnreal]

theorem coeff_phi_matches_product_coeff (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (i : ζ) (k : ℕ) :
    φ (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) ((charpoly_of_component hS 𝒞 i).coeff k)) =
      (∏ σ, (X - C ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).sc_nnreal i σ))).coeff k := by
  rw [phi_agrees_with_chi hφ, ← coeff_map]
  exact congrArg (coeff · k) (discr_charpoly_split_eval hS (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2

theorem coeff_identity (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (i : ζ) (u : away_localization_taylor_remainder_coprime hS 𝒞 k₂) (a : B[X])
    (b : E i → R) (hb : ∀ σ, b σ = φ u * a.eval₂ χ (S.ρ i σ)) (k : ℕ) :
    φ (tail_sum_localized_def hS 𝒞 k₂ i u a k) = ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).lagrange_basis_polynomial_lagrange_interp_polynomials i b).coeff k := by
  have h' := phi_agrees_with_chi hφ
  have hG : (charpoly_of_component hS 𝒞 i).map χ = ∏ τ, (X - C ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).sc_nnreal i τ)) :=
    (discr_charpoly_split_eval hS (h_convolution_2 i) (𝒞.θ i) χ (S.inj.2 i) (S.transfer_solution.2 i)).2
  have hn : (∏ τ, (X - C ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).sc_nnreal i τ))).natDegree <
      (charpoly_of_component hS 𝒞 i).natDegree + 1 := by
    rw [← hG]
    exact Nat.lt_succ_of_le natDegree_map_le
  rw [local_data_structure_local_embedding_approximation_3.lagrange_basis_polynomial_lagrange_interp_polynomials, weighted_partial_product_coeff _ _ hn, tail_sum_localized_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : k < j
  · simp only [h, ↓reduceIte, map_mul, h', ← hG, coeff_map, Finset.mul_sum, hb,
      (discr_charpoly_split_eval hS (h_convolution_2 i) (a * 𝒞.θ i ^ (j - 1 - k)) χ (S.inj.2 i) (S.transfer_solution.2 i)).1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [localized_solution_data_construction, eval₂_mul, eval₂_pow]
    ring
  · simp only [h, ↓reduceIte, map_zero]

theorem W_map_composition_product {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) :
    (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))).map φ = ∏ a, (X - C (S.Θ a)) := by
  rw [map_map, hφ, S.transfer_solution.1]

theorem coeff_phi_matches_product (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (k : ℕ) :
    φ ((charpoly_of_monic hS (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))) (case_poly_family hS 𝒞 k₂ k₁ j)).coeff k) =
      (∏ a, (X - C ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).indexed_scalar_family j a))).coeff k := by
  rw [← coeff_map, (discr_charpoly_split_eval hS (hW.map _) (case_poly_family hS 𝒞 k₂ k₁ j) φ S.inj.1 (W_map_composition_product hφ S)).2]
  simp only [lifted_identity k₁ hφ S]

theorem phi_product_expansion_sum (hW : 𝒞.W.Monic) {A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)]
    (S : 𝒞.specialization_data_local_embedding_approximation χ A E) (μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ) :
    φ (discr_of_monic hS (𝒞.W.map (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂))) (∏ j, case_poly_family hS 𝒞 k₂ k₁ j ^ μ j)) =
      ∑ a, ∏ j, (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).indexed_scalar_family j a ^ μ j := by
  rw [(discr_charpoly_split_eval hS (hW.map _) _ φ S.inj.1 (W_map_composition_product hφ S)).1]
  simp only [eval₂_finset_prod, eval₂_pow, lifted_identity k₁ hφ S]

omit hφ in
theorem nat_degree_linear_product {ι : Type} (t : Finset ι) (c : ι → R) : (∏ i ∈ t, (X - C (c i))).natDegree = t.card := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

theorem range_phi_equals (hW : 𝒞.W.Monic) (h_convolution_2 : ∀ i, (𝒞.substitution_preserves_property i).Monic) {A : Type} {E : ζ → Type} [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.specialization_data_local_embedding_approximation χ A E) :
    Set.range (fun x => φ (resultant_coefficient_map_taylor_remainder_coprime hS 𝒞 k₂ k₁ x)) = (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).triple_from_pair := by
  have combined_param : Fintype.card A = 𝒞.W.natDegree := by
    rw [← hW.natDegree_map χ, S.transfer_solution.1, nat_degree_linear_product, Finset.card_univ]
  have pi_form_sum : ∀ i, Fintype.card (E i) ≤ ∑ i, (𝒞.substitution_preserves_property i).natDegree := fun i => by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => (𝒞.substitution_preserves_property i).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
    rw [← (h_convolution_2 i).natDegree_map χ, S.transfer_solution.2 i, nat_degree_linear_product, Finset.card_univ]
  have lie_algebra_map_abbrev : ∀ i b, ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).lagrange_basis_polynomial_lagrange_interp_polynomials i b).natDegree ≤ ∑ i, (𝒞.substitution_preserves_property i).natDegree := fun i b =>
    natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_C_mul_le _ _).trans
      ((nat_degree_linear_product _ _).trans_le ((Finset.card_le_univ _).trans (pi_form_sum i)))
  have h0 : φ (algebraMap B (away_localization_taylor_remainder_coprime hS 𝒞 k₂) 𝒞.vp * inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ (discr_of_monic hS 𝒞.W (𝒞.e ^ k₂))) =
      (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).fin_function_fin_equiv_combinatorics := by
    rw [map_mul, phi_agrees_with_chi hφ]
    rfl
  have h1 := coeff_phi_matches_product_coeff k₁ hφ h_convolution_2 S
  have h2 := fun i => coeff_identity k₁ hφ h_convolution_2 S i 1 (𝒞.e' i) ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).ep' i) fun σ => by
    rw [map_one, one_mul]
    rfl
  have h3 := fun i => coeff_identity k₁ hφ h_convolution_2 S i (inverse_in_localization_taylor_remainder_coprime hS 𝒞 k₂ 𝒞.D) (𝒞.e' i * 𝒞.off_diagonal_block i)
    ((localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).ep' i * (localized_solution_data_construction hS 𝒞 k₂ k₁ φ S).z i) fun σ => by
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
end construction_data_structure_matrix_quadratic_forms
end bounded_height_framework.height_bound_implications.Loc.taylor_remainder_coprime

namespace bounded_height_framework.height_bound_implications.Loc
open taylor_remainder_coprime

theorem holds_local_embedding_approximation : local_prop := by
  classical
  intro hS B η ζ _ _ _ 𝒞 k₁ k₂ hW h_convolution_2
  obtain ⟨⟨_, N, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (key_element hS 𝒞 k₂))
    (resultant_coefficient_map_taylor_remainder_coprime hS 𝒞 k₂ k₁)
  choose b hb using hb
  let ε := (Fintype.equivFin (coefficient_index_type_taylor_remainder_coprime η ζ (∑ i, (𝒞.substitution_preserves_property i).natDegree) 𝒞.W.natDegree)).symm
  refine ⟨key_element hS 𝒞 k₂, _, N, b ∘ ε, fun R _ _ χ => ⟨unit_implies_separable hW h_convolution_2 χ, fun A E _ _ _ S =>
    ⟨key_element_nonzero hW h_convolution_2 S, fun hu => ?_⟩⟩⟩
  have hφ := IsLocalization.Away.lift_comp (S := away_localization_taylor_remainder_coprime hS 𝒞 k₂) (key_element hS 𝒞 k₂) hu
  refine ⟨_, (fun x => IsLocalization.Away.lift (key_element hS 𝒞 k₂) hu (resultant_coefficient_map_taylor_remainder_coprime hS 𝒞 k₂ k₁ x)) ∘ ε, constructed_poly_is_in_ideal k₁ hφ S,
    constructed_poly_property k₁ hφ hW h_convolution_2 S, fun a => ?_, (ε.surjective.range_comp _).trans (range_phi_equals k₁ hφ hW h_convolution_2 S)⟩
  rw [Function.comp_apply, Function.comp_apply, ← phi_agrees_with_chi hφ (b (ε a)), hb, Algebra.smul_def, map_mul,
    phi_agrees_with_chi hφ, map_pow]

end bounded_height_framework.height_bound_implications.Loc
