module
public import Proofs.integral_element_polynomials

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace implication_to_derivation_height_main_4
variable {G : ℕ → ℕ}

theorem algebraic_dependence_degree_two_algebraic_dependence_and_iteration_bounds {τ K : Type} [CommRing K] (y : τ → K) (t : τ) : bounded_dependence_with_constant 2 y (y t) := by
  have kernel_nonzero : (X none - X (some t) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Option.some_ne_none t (X_injective h).symm
  have hb : bounded_height_number_field_structure 2 (X none - X (some t) : MvPolynomial (Option τ) ℤ) := (poly_variable_degree_bound none).sub_2 (poly_variable_degree_bound (some t))
  have ha : aeval (fun o : Option τ => o.elim (y t) y) (X none - X (some t) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, aeval_X, aeval_X]
    exact sub_self _
  exact ⟨_, kernel_nonzero, hb, ha⟩

theorem ring_hom_commutes_with_aeval_derivation_aeval_identities {σ K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (v : σ → K)
    (H : MvPolynomial σ ℤ) : f (aeval v H) = aeval (fun s => f (v s)) H := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ K')]
  rfl

theorem algebraic_independence_sum_extension {τ τ' K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {w : τ → K} {y : τ' → K'}
    (j : τ → τ') (hj : Function.Injective j) (hy : ∀ t, y (j t) = f (w t)) {g : ℕ} {x : K}
    (h : bounded_dependence_with_constant g w x) : bounded_dependence_with_constant g y (f x) := by
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, h_coeff_degree_3⟩ := h
  have h1 : rename (Option.map j) H ≠ 0 := fun h0 =>
    h_alg_indep_apply (rename_injective _ (Option.map_injective hj) (h0.trans (map_zero _).symm))
  have e : ((fun o : Option τ' => o.elim (f x) y) ∘ Option.map j) = fun o => f (o.elim x w) := by
    funext o
    cases o
    · rfl
    · exact hy _
  have h2 : aeval (fun o : Option τ' => o.elim (f x) y) (rename (Option.map j) H) = 0 := by
    rw [aeval_rename, e, ← ring_hom_commutes_with_aeval_derivation_aeval_identities, h_coeff_degree_3, map_zero]
  exact ⟨_, h1, h_second_component_16.rename _, h2⟩

theorem constants_algebraically_independent {τ k K : Type} [Field k] [CommRing K] [Algebra k K] (y : τ → K) {θ : k} {g : ℕ}
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (mu_factor : bounded_height_number_field_structure g μ) (mu_property_x : aeval (fun _ => θ) μ = 0) :
    bounded_dependence_with_constant g y (algebraMap k K θ) := by
  have h1 : rename (fun _ : Unit => (none : Option τ)) μ ≠ 0 := fun h0 =>
    hμ0 (rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm))
  have h2 : aeval (fun o : Option τ => o.elim (algebraMap k K θ) y) (rename (fun _ : Unit => (none : Option τ)) μ) = 0 := by
    rw [aeval_rename]
    exact (ring_hom_commutes_with_aeval_derivation_aeval_identities (algebraMap k K) (fun _ => θ) μ).symm.trans (by rw [mu_property_x, map_zero])
  exact ⟨_, h1, mu_factor.rename _, h2⟩

theorem aeval_option_map {σ k K : Type} [Field k] [CommRing K] [Algebra k K] (θ : k) (v : σ → K)
    (q : MvPolynomial (Option σ) ℤ) :
    aeval v (aeval (fun o : Option σ => o.elim (C θ) X) q) = aeval (fun o => o.elim (algebraMap k K θ) v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem iterate_monotone_in_argument (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  place_transfer_via_polynomial.iterate_monotone_teichmuller_lift_construction_3 hG g h

theorem lower_bound_linear_growth_derivations_and_transcendence (hG : good_function_structure_probabilistic_independence_bounds G) (c : ℕ) : 3 * c + 4 ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 c]

theorem count_scaled (hG : good_function_structure_probabilistic_independence_bounds G) (g m : ℕ) (hm : m ≤ 2 * g + 1) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G^[3] g := by
  have hgg : g < G g := place_transfer_via_polynomial.grow_gt_id hG g
  have h_iso : G g < G (G g) := place_transfer_via_polynomial.grow_gt_id hG _
  have h1 : 2 ^ (g + 1) + 1 ≤ G g := by
    have h2 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (g + 2) ^ (g + 1) < (g + 2) ^ (g + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h2 : (g + 1) ^ m ≤ G (G g) := by
    have h4 : 2 * g + 1 ≤ G g := by have := lower_bound_linear_growth_derivations_and_transcendence hG g; omega
    calc (g + 1) ^ m ≤ (2 * g + 3) ^ (2 * g + 3) :=
          (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (2 * g + 1) := hG.2 _
      _ ≤ G (G g) := hG.1 h4
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G g ^ G (G g) :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
    _ ≤ (G (G g) + 2) ^ (G (G g) + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G g)) := hG.2 _

open Classical in
def law_polynomials_finset (S : number_field_setup) : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :=
  Finset.univ.image fun p : Fin S.G.n × Fin (S.r + 1) => S.G.law p.1 p.2

open Classical in
theorem law_poly_mem_finset (S : number_field_setup) (j : Fin S.G.n) (l : Fin (S.r + 1)) : S.G.law j l ∈ law_polynomials_finset S :=
  Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩

theorem law_finset_card_bound (hG : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) {g : ℕ} {θ : S.k} (hL : S.G.polynomial_evaluation_condition_derivation_height_main g θ)
    (hr : S.r + 1 ≤ g) : (law_polynomials_finset S).card ≤ G^[3] g := by
  classical
  obtain ⟨s, hs, hcard⟩ := bounded_multivariate_polynomial_finset_existence (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) g
  have hsub : law_polynomials_finset S ⊆ s.image fun q => aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    exact Finset.mem_image.2 ⟨q, hs q hq, e⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard.trans (count_scaled hG g _ ?_)))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

theorem iterate_G_succ (n g : ℕ) : G (G^[n] g) = G^[n + 1] g := (Function.iterate_succ_apply' G n g).symm

theorem main_algebraic_evaluation (h_closed_bound : size_bound_class.entropy_admissibility G) (hG : good_function_structure_probabilistic_independence_bounds G) (S : number_field_setup) {g : ℕ} {θ : S.k} (hL : S.G.polynomial_evaluation_condition_derivation_height_main g θ)
    (hr : S.r + 1 ≤ g) (E : alg_indep_data_algebraic_independence_bounding) [Algebra S.k E.K] (hτ : Fintype.card E.τ ≤ G g) {X₀ Y₀ : Fin (S.r + 1) → E.K}
    (hθ : bounded_dependence_with_constant g E.y (algebraMap S.k E.K θ)) (hX : ∀ l, bounded_dependence_with_constant (G^[4] g) E.y (X₀ l))
    (hY : ∀ l, bounded_dependence_with_constant (G^[4] g) E.y (Y₀ l)) (b b' : Fin (S.r + 1)) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ law_polynomials_finset S) :
    E.good_tuple_structure_truncated_gauge_approximation (G^[8] g) (eval_term S θ (law_polynomials_finset S) X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) ∧
      bounded_dependence_with_constant (G^[8] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
  classical
  have hA := h_closed_bound.height_closed_under_ring_ops
  have h_g_dominates : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_monotone_in_argument hG g h
  have h_g4_le_a : g ≤ G^[4] g := le_trans (by omega) (place_transfer_via_polynomial.iterate_growth_bound_growing_function_iteration_bounds hG g 4)
  have analyticity_hyp : ∀ d ∈ law_polynomials_finset S, bounded_dependence_with_constant (G^[5] g) E.y (aeval (Sum.elim X₀ Y₀) d) := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    rw [← e, aeval_option_map]
    have hw : ∀ o, bounded_dependence_with_constant (G^[4] g) E.y
        ((fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) o) := by
      rintro (_ | (l | l))
      · exact hθ.mono h_g4_le_a
      · exact hX l
      · exact hY l
    have := (h_closed_bound.bounded_degree_polynomial_representation_height_integrality_etale_results E (G^[4] g) (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)))).1 _
      (aeval (fun o => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) q) hw
      ⟨q, 1, hq.mono h_g4_le_a, one_is_approximable_at_every_degree _, by simp, by simp⟩
    rwa [iterate_G_succ (G := G)] at this
  have hinv : bounded_dependence_with_constant (G^[6] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
    have := size_bound_class.inverse_and_integer_relation_preservation.mem_inv_x hA (analyticity_hyp d₀ hd₀)
    rwa [iterate_G_succ (G := G)] at this
  have hcard : (law_polynomials_finset S).card ≤ G^[3] g := law_finset_card_bound hG S hL hr
  have im_lower_bound_relaxation : 3 * G^[3] g + 4 ≤ G^[4] g := by
    have := lower_bound_linear_growth_derivations_and_transcendence hG (G^[3] g)
    rwa [iterate_G_succ (G := G)] at this
  have hg3 : g ≤ G^[3] g := le_trans (by omega) (place_transfer_via_polynomial.iterate_growth_bound_growing_function_iteration_bounds hG g 3)
  refine ⟨⟨hτ.trans (h_g_dominates (i := 1) (by omega)), ?_, ?_⟩, hinv.mono (h_g_dominates (by omega))⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe]
    have := h_g_dominates (i := 4) (j := 8) (by omega)
    omega
  · rintro (_ | _ | l | (_ | _) | d)
    · exact (analyticity_hyp d₀ hd₀).mono (h_g_dominates (by omega))
    · exact hθ.mono (h_g4_le_a.trans (h_g_dominates (by omega)))
    · rcases l with l | l
      · exact (hX l).mono (h_g_dominates (by omega))
      · exact (hY l).mono (h_g_dominates (by omega))
    · have := size_bound_class.inverse_and_integer_relation_preservation.mem_inv_x hA (hY b')
      rw [iterate_G_succ (G := G)] at this
      exact this.mono (h_g_dominates (by omega))
    · have := size_bound_class.inverse_and_integer_relation_preservation.mem_inv_x hA (hX b)
      rw [iterate_G_succ (G := G)] at this
      exact this.mono (h_g_dominates (by omega))
    · have := (hA E (G^[6] g) _ _ ((analyticity_hyp d.1 d.2).mono (h_g_dominates (by omega))) hinv).2.1
      rw [iterate_G_succ (G := G)] at this
      simp only [eval_term, div_eq_mul_inv]
      exact this.mono (h_g_dominates (by omega))

end implication_to_derivation_height_main_4
end valuation_height_bounds_4.derivation_height_main
