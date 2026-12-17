module

public import Proofs.multivar_poly_vanishing
public import Proofs.poly_coefficient_norms
public import Proofs.fast_growing_iterate_bounds

public section

namespace bounded_height_framework_2.linear_recurrence_and_polynomial_bounds.primcodable_structure
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P 0).1 h hP

private theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : g ≤ g') (hq : bounded_univariate_poly_of_mv g q) : bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => poly_degree_monotone_algebraic_independence_bounding h (hq.2 k)⟩

private theorem height_rename_height_degree_bounds_2 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem degree_neg_height_degree_bounds_2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P 0).2.2.2.2.1 hP

private theorem coeff_bound_mul_coefficient_bound_shift {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P)
    (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem coeff_bound_variable_coefficient_bound_shift {σ : Type} (l : σ) : bounded_height_number_field_conditions 1 (X l : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 l

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

private theorem one_has_property {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  simpa using (bounded_poly_closure_properties_holds σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private def sum_elim_split_ball_containment_transcendence {ι β : Type} [DecidableEq ι] {T : Finset ι} (i : ι) (b : β) (l : T) :
    β ⊕ T.erase i :=
  if h : l.1 = i then .inl b else .inr ⟨l.1, Finset.mem_erase.2 ⟨h, l.2⟩⟩

private theorem sum_elim_split_commutes {ι β F : Type} [DecidableEq ι] {T : Finset ι} {i : ι}
    (b : β) (t : ι → F) (v : β → F) (ratio_le_sum_cross : v b = t i) :
    Sum.elim v (fun l : T.erase i => t l) ∘ sum_elim_split_ball_containment_transcendence i b = fun l : T => t l := by
  funext l
  by_cases h : l.1 = i
  · simp [sum_elim_split_ball_containment_transcendence, h, ratio_le_sum_cross]
  · simp [sum_elim_split_ball_containment_transcendence, h]

theorem lift_preserves_transcendence : lift_preservation_implies_sieve := by
  intro G G' hGG' h_intro_70 h_valuation_norm ι F _ _ _ g T i t x _ hti hx
  have h_closed_bound := growth_hierarchy_axioms_holds G hGG'.1
  have hlt : ∀ b, b < G b := h_closed_bound.1
  set w : T.erase i → F := fun l => t l
  set u : T → F := fun l => t l
  obtain ⟨μ, mu_factor, h_mu_prop_2, h_mu_property, mu_existence, -⟩ := h_valuation_norm _ F g w (t i) hti
  obtain ⟨ν, term_dviqcj, h_fourth_component_10, h_fourth_7, h_nu_prop, -⟩ := h_valuation_norm _ F g u x hx
  set a := ν.leadingCoeff
  have x_minus_base : bounded_univariate_poly_of_mv (G g) (Polynomial.X - Polynomial.C (rename (sum_elim_split_ball_containment_transcendence i ()) a)) := by
    refine ⟨by rw [Polynomial.natDegree_X_sub_C]; have := hlt g; omega, fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa using degree_neg_height_degree_bounds_2 (height_rename_height_degree_bounds_2 (sum_elim_split_ball_containment_transcendence i ()) (term_dviqcj.2 ν.natDegree))
    · simpa using one_has_property (G g)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using coeff_bound_zero_coefficient_bound_shift (G g)
  obtain ⟨χ, e, h_chi_property, h_chi_prop_2, h_last_cond⟩ := h_intro_70 (T.erase i) Unit (G g) (fun _ => μ)
    (Polynomial.X - Polynomial.C (rename (sum_elim_split_ball_containment_transcendence i ()) a)) (by have := hlt g; simp; omega)
    (fun _ => ⟨mu_factor, h_mu_prop_2⟩) x_minus_base (Polynomial.monic_X_sub_C _)
  have h_chi_3 : eval_multivar_poly_at_point w (aeval u a) χ = 0 := by
    have hs : Sum.elim (fun _ : Unit => t i) w ∘ sum_elim_split_ball_containment_transcendence i () = u :=
      sum_elim_split_commutes () t _ rfl
    refine h_last_cond F w (fun _ => t i) _ (fun _ => mu_existence) ?_
    simp [eval_multivar_poly_at_point, aeval_rename, hs]
  have hua : aeval u a ≠ 0 := h_fourth_7
  let _ : Invertible (aeval u a) := invertibleOfNonzero hua
  have h_degree_bound_40 : has_degree_bound_vanishing (G (G g)) w (aeval u a)⁻¹ := by
    refine ⟨χ.reverse, ⟨(Polynomial.reverse_natDegree_le χ).trans h_chi_property.1, fun k => ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_reverse]
      exact h_chi_property.2 _
    · simpa [Polynomial.coeff_zero_reverse, h_chi_prop_2] using pow_ne_zero e h_mu_property
    · rw [← invOf_eq_inv]
      exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ χ).2 h_chi_3
  obtain ⟨ρ, num_den_bound, h_rho_cond, rho_witness, hρr, -⟩ := h_valuation_norm _ F (G (G g)) w _ h_degree_bound_40
  set h : Polynomial (MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := Polynomial.X ^ ν.natDegree +
    Polynomial.C (X (.inl 1)) * ν.eraseLead.map (rename (sum_elim_split_ball_containment_transcendence i (0 : Fin 2))).toRingHom
  have h_iso : G g ≤ G (G (G g)) := (hlt _).le.trans (hlt _).le
  have h_div_case : h.natDegree ≤ ν.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
  have monic_proof : h.Monic := by
    refine (Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_map_le.trans_lt ?_)
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.eraseLead_natDegree_le _).trans_lt (Nat.sub_lt h_fourth_component_10 one_pos)
  have h_bounded_poly : bounded_univariate_poly_of_mv (G (G (G g))) h := by
    refine ⟨h_div_case.trans (term_dviqcj.1.trans h_iso), fun k => ?_⟩
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.eraseLead_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k = ν.natDegree
    · simpa [hk] using one_has_property _
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : 1 + G g ≤ G (G (G g)) := by
        have := hlt (G g)
        have := hlt (G (G g))
        omega
      have hX : bounded_height_number_field_conditions 1 (X (.inl 1) : MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := coeff_bound_variable_coefficient_bound_shift _
      have hr := height_rename_height_degree_bounds_2 (sum_elim_split_ball_containment_transcendence i (0 : Fin 2)) (term_dviqcj.2 k)
      exact poly_degree_monotone_algebraic_independence_bounding hle (coeff_bound_mul_coefficient_bound_shift hX hr)
  obtain ⟨χ', e', h_chi_prime_exists, h_char_exists, h_last_21⟩ := h_intro_70 (T.erase i) (Fin 2) (G (G (G g))) ![μ, ρ] h
    (by have := hlt (G (G g)); have := hlt (G g); have := hlt g; simp; omega)
    (by simp [Fin.forall_fin_two, h_mu_prop_2, h_rho_cond, num_den_bound, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 h_iso mu_factor]) h_bounded_poly monic_proof
  have hxr : eval_multivar_poly_at_point w x χ' = 0 := by
    refine h_last_21 F w ![t i, (aeval u a)⁻¹] x (by simp [Fin.forall_fin_two, mu_existence, hρr]) ?_
    have hs : Sum.elim ![t i, (aeval u a)⁻¹] w ∘ sum_elim_split_ball_containment_transcendence i (0 : Fin 2) = u :=
      sum_elim_split_commutes 0 t _ rfl
    have hc : (aeval (R := ℤ) (Sum.elim ![t i, (aeval u a)⁻¹] w)).toRingHom.comp
        (rename (R := ℤ) (sum_elim_split_ball_containment_transcendence i (0 : Fin 2))).toRingHom = (aeval (R := ℤ) u).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, hs]
    have hν := h_nu_prop
    rw [eval_multivar_poly_at_point, ← Polynomial.eraseLead_add_C_mul_X_pow ν] at hν
    simp only [eval_multivar_poly_at_point, h, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_map, hc] at hν ⊢
    rw [eq_neg_of_add_eq_zero_left hν]
    simp [a, hua]
  refine ⟨χ', poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 ?_ h_chi_prime_exists, ⟨χ'.natDegree, ?_⟩, hxr⟩
  · exact (h_closed_bound.2.2.2.1 4 99 g g (by norm_num) le_rfl).trans (hGG'.2 g)
  · simpa [h_char_exists, Fin.prod_univ_two] using pow_ne_zero e' (mul_ne_zero h_mu_property rho_witness)

end bounded_height_framework_2.linear_recurrence_and_polynomial_bounds.primcodable_structure
