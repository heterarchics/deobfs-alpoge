import Proofs.hahn_series_algebra
import Proofs.domain_complex_embedding

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem discriminant_map_commutes {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (ρ : R →+* S) {p : R[X]}
    (hp : p.Monic) : (p.map ρ).discr = ρ p.discr := by
  have := ρ.domain_nontrivial
  rcases Nat.eq_zero_or_pos p.natDegree with h | h
  · rw [eq_one_of_monic_natDegree_zero hp h, Polynomial.map_one, ← C_1, ← C_1, discr_C, discr_C, map_one]
  · have h₁ := resultant_deriv (natDegree_pos_iff_degree_pos.1 h)
    have h₂ := resultant_deriv (f := p.map ρ) (natDegree_pos_iff_degree_pos.1 (by rwa [hp.natDegree_map]))
    rw [hp.natDegree_map, derivative_map, resultant_map_map, h₁, (hp.map ρ).leadingCoeff, hp.leadingCoeff] at h₂
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at h₂
    exact ((isUnit_one.neg.pow _).mul_left_cancel h₂).symm

theorem quadratic_extension_data.unique_2 (hF : discriminant_and_separability) (hD : monic_discriminant_and_inclusion) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    {u v : integral_data k d} (hA : order_gap_property A γ) (hk : 0 < k) (hu : quadratic_extension_data φ f u) (frame_derivative_formula : quadratic_extension_data φ f v) : u = v := by
  refine Prod.ext ((hF A γ k φ f hA hk hu.1 hu.2.1).2.1.unique hu.2.2.1 frame_derivative_formula.2.2.1) (coeff_vec_injective ?_)
  exact (hD A γ k φ f hA hk hu.1 hu.2.1).1.unique ⟨coeff_vec_monic _, hu.2.2.2⟩ ⟨coeff_vec_monic _, frame_derivative_formula.2.2.2⟩

theorem conclusion_c_established : conclusion_c_uniform_discriminant_chain := by
  intro cl product_gaussian_measure fl dl valuation_subalgebra_mul_closed teichmuller_rep_eval g k d P S G C a a' hk hg hd hC hc ha ha'
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, fun _ => hS _, fun _ => hS _, hS _, fun p => isEmptyElim p⟩
  obtain ⟨C₀, hC₀, is_unit_preserved_under_ring_map⟩ := teichmuller_rep_eval g P S G C hC hc
  obtain ⟨c, hc₀, H⟩ := valuation_subalgebra_mul_closed g k d hk hd
  let a₀ : Fin k → S := fun j => ⟨_, ha j⟩
  let h_cond_p0_prime : Fin (k + 1) → S := fun j => ⟨_, ha' j⟩
  obtain ⟨h₁, h₂⟩ := ((cl g S C₀ hC₀).2.2.2.1 k hg (shift C₀ k a₀)).2 ⟨_, rfl⟩
  obtain ⟨h₃, h₄⟩ := ((cl g S C₀ hC₀).2.2.2.1 (k + 1) (hg.trans k.le_succ) (shift C₀ (k + 1) h_cond_p0_prime)).2 ⟨_, rfl⟩
  obtain ⟨e, D, hD⟩ := H S C₀ _ _ hC₀ h₁ h₃ h₂ h₄
  let b : Fin d → S := fun i => (c : ℂ)⁻¹ • D.coeff i
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  refine ⟨fun p => (fun i => ev p (e i), fun i => ev p (b i)), fun i => (e i).2, fun i => (b i).2, ?_, fun p => ?_⟩
  · let q : S[X] := X ^ d + ∑ i : Fin d, Polynomial.C (b i) * X ^ (i : ℕ)
    have hq : ∀ p, (pad_with_N fun i => ev p (b i)).discr = ev p q.discr := fun p => by
      rw [← discriminant_map_commutes (ev p) (monic_X_pow_add (degree_sum_fin_lt b))]
      simp only [pad_with_N, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    simp only [hq]
    exact q.discr.2
  · rw [← is_unit_preserved_under_ring_map p]
    intro φ f hφ hf v
    obtain ⟨u, hu, he, hb⟩ := hD (ev p) φ f (hφ.trans (shift_commutes_with_ring_map C₀ (ev p) a₀)) (hf.trans (shift_commutes_with_ring_map C₀ (ev p) h_cond_p0_prime))
    have h : u = (fun i => ev p (e i), fun i => ev p (b i)) := Prod.ext he (funext fun i => by
      have h := congrArg (coeff · i) hb
      simp only [coeff_map, coeff_C_mul, interp_poly_coeff_root_continuity_and_factorization] at h
      change _ = (c : ℂ)⁻¹ * ev p (D.coeff i)
      rw [h, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hc₀)])
    exact ⟨fun frame_derivative_formula => (frame_derivative_formula.unique_2 fl dl (product_gaussian_measure.1 g _ ((cl g S C₀ hC₀).2.2.2.2 ℂ (ev p)).1) hk hu).trans h,
      fun frame_derivative_formula => frame_derivative_formula.trans h.symm ▸ hu⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
