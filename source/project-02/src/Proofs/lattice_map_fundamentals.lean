module
public import Proofs.hilbert_iancu_lattice_data

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {κ : Type} {N n m : ℕ} {R S : Type} [CommRing R] [CommRing S] {L : hilbert_iancu_data κ R} {t : hilbert_iancu_auxiliary_data κ N R}

theorem hilbert_iancu_data.lattice_map_discriminant (L : hilbert_iancu_data κ R) (f : R →+* S) : (L.pair_data_map f).shifted_branch_polynomial = L.shifted_branch_polynomial.map f := by
  simp [hilbert_iancu_data.shifted_branch_polynomial, hilbert_iancu_data.pair_data_map, Polynomial.map_mul, Polynomial.map_sub]

theorem hilbert_iancu_data.good_pair_condition_lattice_auxiliary_polynomial.map (h : L.good_pair_condition_lattice_auxiliary_polynomial n m) (f : R →+* S) : (L.pair_data_map f).good_pair_condition_lattice_auxiliary_polynomial n m := by
  refine ⟨h.coeff_one_degree_le.map (mapRingHom f), h.coeff_one_degree_le_2.map f, ?_⟩
  simp only [hilbert_iancu_data.pair_data_map]
  rw [← map_mul, h.unit, map_one]

theorem hilbert_iancu_auxiliary_data.map_map_composition_hahn_series_coefficients_and_embeddings {T : Type} [CommRing T] (t : hilbert_iancu_auxiliary_data κ N R) (f : R →+* S) (g : S →+* T) :
    (t.pair_data_map f).pair_data_map g = t.pair_data_map (g.comp f) := by
  simp only [hilbert_iancu_auxiliary_data.pair_data_map, Polynomial.map_map, mapRingHom_comp]

theorem hilbert_iancu_auxiliary_data.lattice_finite_index_finite_field [Finite κ] (t : hilbert_iancu_auxiliary_data κ N R) : t.bad_prime_set.Finite := by
  exact (Set.finite_iUnion fun c => finite_zero_set_bivariate (t.χ c)).union
    (Set.finite_iUnion fun γ => finite_zero_set_univariate (t.τ γ))

theorem hilbert_iancu_auxiliary_data.lattice_map_underlying_set (t : hilbert_iancu_auxiliary_data κ N R) (f : R →+* S) : (t.pair_data_map f).bad_prime_set = f '' t.bad_prime_set := by
  simp only [hilbert_iancu_auxiliary_data.bad_prime_set, hilbert_iancu_auxiliary_data.pair_data_map, zero_set_map_bivariate, zero_set_map_univariate, Set.image_union, Set.image_iUnion]

theorem hilbert_iancu_auxiliary_data.lattice_lift_subring {A : Subring R} (h : t.bad_prime_set ⊆ A) :
    ∃ t' : hilbert_iancu_auxiliary_data κ N A, t'.pair_data_map A.subtype = t := by
  choose χ' hχ' using fun c => coefficients_in_subring_lift_bivariate (A := A) (q := t.χ c) fun x hx =>
    h (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩))
  choose τ' hτ' using fun γ => bounded_height_framework.linear_recurrence_and_polynomial_bounds.lattice_lift_subring (A := A) (q := t.τ γ) fun x hx =>
    h (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩))
  refine ⟨⟨χ', τ'⟩, ?_⟩
  cases t
  simp only [hilbert_iancu_auxiliary_data.pair_data_map, hχ', hτ']

private theorem lattice_sum_expression_map (t : hilbert_iancu_auxiliary_data κ N R) (L : hilbert_iancu_data κ R) (f : R →+* S) (c : κ) :
    (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.shifted_branch_polynomial) * L.num c ^ j *
      C (L.D.comp L.shifted_branch_polynomial) ^ (L.wt c * (n * m - j))).map (mapRingHom f) =
    ∑ j ∈ Finset.range (n * m + 1), C ((((t.pair_data_map f).χ c).coeff j).comp (L.pair_data_map f).shifted_branch_polynomial) *
      (L.pair_data_map f).num c ^ j *
        C ((L.pair_data_map f).D.comp (L.pair_data_map f).shifted_branch_polynomial) ^ ((L.pair_data_map f).wt c * (n * m - j)) := by
  rw [hilbert_iancu_data.lattice_map_discriminant]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, coe_mapRingHom,
    Polynomial.map_comp, hilbert_iancu_auxiliary_data.pair_data_map, hilbert_iancu_data.pair_data_map, coeff_map]

private theorem lattice_tau_and_composition_map [Fintype κ] (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (t : hilbert_iancu_auxiliary_data κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.pair_data_map f).τ γ * (L.pair_data_map f).D ^ (∑ c, (L.pair_data_map f).wt c * γ c) ∧
    ((iterated_coeff_sum n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (iterated_coeff_sum n m (L.pair_data_map f).G (L.pair_data_map f).π (∏ c, (L.pair_data_map f).num c ^ (γ c : ℕ))).comp
        (C (L.pair_data_map f).ρ * X + C (L.pair_data_map f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, hilbert_iancu_auxiliary_data.pair_data_map, hilbert_iancu_data.pair_data_map], ?_⟩
  have hP : (∏ c, (L.pair_data_map f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, hilbert_iancu_data.pair_data_map]
  rw [hP, show (L.pair_data_map f).G = L.G.map (mapRingHom f) from rfl, show (L.pair_data_map f).π = L.π.map f from rfl,
    iterated_coeff_sum_commutes_with_ring_hom f hm hL.coeff_one_degree_le.pad_with_N hL.coeff_one_degree_le_2, Polynomial.map_comp]
  simp [hilbert_iancu_data.pair_data_map]

variable [Fintype κ]

theorem hilbert_iancu_auxiliary_data.triple_lattice_condition.map (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m) (h : t.triple_lattice_condition L n m) (f : R →+* S) :
    (t.pair_data_map f).triple_lattice_condition (L.pair_data_map f) n m := by
  refine ⟨fun c => (h.monic c).map (mapRingHom f), fun c => ?_, fun γ => ?_⟩
  · rw [← lattice_sum_expression_map]
    exact Polynomial.map_dvd _ (h.eqn c)
  · obtain ⟨h1, h2⟩ := lattice_tau_and_composition_map hm hL t f γ
    rw [← h1, ← h2, h.trace γ]

theorem hilbert_iancu_auxiliary_data.triple_lattice_condition.t_condition_local_global {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : jointly_injective_family f) (hm : 0 < m) (hL : L.good_pair_condition_lattice_auxiliary_polynomial n m)
    (h : ∀ o, (t.pair_data_map (f o)).triple_lattice_condition (L.pair_data_map (f o)) n m) : t.triple_lattice_condition L n m := by
  refine ⟨fun c => hf.polynomial.degree_le_bounded_by_family fun o => (h o).monic c, fun c => ?_, fun γ => ?_⟩
  · refine hf.polynomial.int_div_coe_div hL.coeff_one_degree_le.pad_with_N fun o => ?_
    rw [lattice_sum_expression_map]
    exact (h o).eqn c
  · refine hf.polynomial.eq fun o => ?_
    obtain ⟨h1, h2⟩ := lattice_tau_and_composition_map hm hL t (f o) γ
    simp only [coe_mapRingHom]
    rw [h1, h2]
    exact (h o).trace γ

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
