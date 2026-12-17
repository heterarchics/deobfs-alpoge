import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

section
variable {n : ℕ} {G : ℕ → ℕ}

private lemma lift_growth_lower_bound_height_bound_implication_chain (hg : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hg.2 b)

private lemma iterate_monotone_teichmuller_lift_construction_3 (hg : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hg.1.iterate i hb).trans (monotone_nat_of_le_succ (f := fun k => G^[k] b') (fun k => by
    simp only [Function.iterate_succ_apply']
    exact (Nat.le_add_right _ 2).trans (lift_growth_lower_bound_height_bound_implication_chain hg _)) hij)

private lemma G_apply_iterate_bound (hg : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hg.1 hx

private lemma iterate_sum_product_power_bound (hg : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set m := G^[i] b
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hg.2 m)
  refine ⟨le_trans ?_ h2, le_trans ?_ h2, ((Nat.pow_le_pow_left (hx.trans (by omega)) y).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (hg.2 m)⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]

private lemma poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_structure g P) :
    bounded_height_number_field_structure g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private lemma valuation_neg_ball_containment_transcendence {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) : bounded_height_number_field_structure g (-P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.1 h

private lemma height_bound_addition_bound_increases {σ : Type} {g : ℕ} {P P' : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) (h' : bounded_height_number_field_structure g P') :
    bounded_height_number_field_structure (g + 1) (P + P') :=
  (bounded_poly_closure_properties_holds σ σ g g P P').2.2.2.2.2.1 h h'

private lemma degree_of_variable {σ : Type} (i : σ) : bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 i

private lemma height_pow_number_field_approximation_and_witt_vectors {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) (k : ℕ) :
    bounded_height_number_field_structure (k * g) (P ^ k) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.1 h k

private lemma cone_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P) (i : σ) :
    bounded_height_number_field_structure (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.1 h i

private lemma cone_aeval {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, bounded_height_number_field_structure g' (f i)) : bounded_height_number_field_structure (g + g * g') (aeval f P) :=
  (bounded_poly_closure_properties_holds σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 h f hf

private lemma evaluation_divisibility_monotone {ι K : Type} [CommRing K] {g g' : ℕ} {y : ι → K} {u : K} (h : g ≤ g')
    (hu : bounded_dependence_with_constant g y u) : bounded_dependence_with_constant g' y u :=
  let ⟨H, hH, hb, hz⟩ := hu
  ⟨H, hH, poly_degree_monotone_algebraic_independence_bounding h hb, hz⟩

private lemma singleton_element {ι K : Type} [CommRing K] (y : ι → K) (l : ι) : bounded_dependence_with_constant 2 y (y l) := by
  refine ⟨X none + -X (some l), fun h => ?_, height_bound_addition_bound_increases (degree_of_variable none) (valuation_neg_ball_containment_transcendence (degree_of_variable (some l))), ?_⟩
  · have := congrArg (eval fun o : Option ι => if o = none then (1 : ℤ) else 0) h
    simp at this
  · simp

private lemma cone_vanishing_at_smaller_exponent {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.good_hypothesis z e') : X.good_hypothesis z e :=
  fun f hf => hz f (evaluation_divisibility_monotone h hf)

private lemma val_zero_cone_fundamental_theory {K E : Type} [Field K] [Field E] (z : ring_hom_data K E) : z.val 0 = 0 := by
  unfold ring_hom_data.val
  split_ifs with h
  · exact map_zero z.φ
  · exact absurd z.A.zero_mem h

private lemma size_monotone_inductive_step_arithmetic {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.has_nat_size s) : Q.has_nat_size s' :=
  ⟨hQ.1.trans h, fun i => ⟨poly_degree_monotone_algebraic_independence_bounding h (hQ.2 i).1,
    fun S => ⟨poly_degree_monotone_algebraic_independence_bounding h ((hQ.2 i).2 S).1, poly_degree_monotone_algebraic_independence_bounding h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma ring_hom_commutes_with_aeval_adic_valuation_main_theorems {K M σ : Type} [CommRing K] [CommRing M] (ρ : K →+* M) (u : σ → K)
    (P : MvPolynomial σ ℤ) : ρ (aeval u P) = aeval (ρ ∘ u) P :=
  comp_aeval_apply u ρ.toIntAlgHom P

private lemma option_elim_compose_cone_fundamental_theory {K M : Type} (θ : K → M) (u : K) (t : Fin n → K) :
    (fun o : Option (Fin n) => o.elim (θ u) (θ ∘ t)) = θ ∘ fun o => o.elim u t := by
  funext o
  cases o <;> rfl

private def transcendence_cone_data.cone_mk (X : transcendence_cone_data n) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin n
  y := X.τ
  indep := X.basis.1

private lemma solution_ring_hom_map {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) {x : Fin Q.N → K}
    (h : Q.is_cone_point x) : Q.is_cone_point (ρ ∘ x) := by
  obtain ⟨h0, l, hl⟩ := h
  exact ⟨fun i => by rw [← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, h0 i, map_zero], l, by rw [← ring_hom_commutes_with_aeval_adic_valuation_main_theorems]; exact (map_ne_zero ρ).2 hl⟩

private lemma aeval_preserved_under_ring_hom {K M : Type} [Field K] [Field M] (ρ : K →+* M) {u : K} {t : Fin n → K}
    {P : MvPolynomial (Option (Fin n)) ℤ} (h0 : aeval (fun o : Option (Fin n) => o.elim u t) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u t) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (ρ u) (ρ ∘ t)) (pderiv none P) ≠ 0 := by
  rw [option_elim_compose_cone_fundamental_theory, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, h0, map_zero]
  exact ⟨rfl, (map_ne_zero ρ).2 h1⟩

private lemma valuation_commutes_with_aeval_algebraic_independence_derivations_2 (hV : evaluation_at_maximal_ideal G) {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {g : ℕ} (hn : n ≤ g)
    (hz : X.good_hypothesis z (G g)) {ι : Type} [Fintype ι] {w : ι → X.K} (hw : ∀ i, bounded_dependence_with_constant g X.τ (w i))
    (p : MvPolynomial ι ℤ) :
    z.val (aeval w p) = aeval (z.val ∘ w) p ∧ (bounded_height_number_field_structure g p → aeval (z.val ∘ w) p = 0 → aeval w p = 0) :=
  ((hV g n X E z hn hz).2.2 ι w hw).1 p

private lemma valuation_preserves_vanishing_with_derivative (hV : evaluation_at_maximal_ideal G) {X : transcendence_cone_data n} {E : Type} [Field E] {z : ring_hom_data X.K E} {g : ℕ}
    (hn : n ≤ 2 * g) (h2 : 2 ≤ 2 * g) (hz : X.good_hypothesis z (G (2 * g))) {u : X.K} (hu : bounded_dependence_with_constant (2 * g) X.τ u)
    {P : MvPolynomial (Option (Fin n)) ℤ} (hP : bounded_height_number_field_structure g P)
    (h0 : aeval (fun o : Option (Fin n) => o.elim u X.τ) P = 0)
    (h1 : aeval (fun o : Option (Fin n) => o.elim u X.τ) (pderiv none P) ≠ 0) :
    aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val u) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
  have hw : ∀ o : Option (Fin n), bounded_dependence_with_constant (2 * g) X.τ (o.elim u X.τ) := by
    rintro (_ | l)
    · exact hu
    · exact evaluation_divisibility_monotone h2 (singleton_element X.τ l)
  rw [option_elim_compose_cone_fundamental_theory]
  refine ⟨by rw [← (valuation_commutes_with_aeval_algebraic_independence_derivations_2 hV hn hz hw P).1, h0, val_zero_cone_fundamental_theory], fun h => h1 ?_⟩
  exact (valuation_commutes_with_aeval_algebraic_independence_derivations_2 hV hn hz hw _).2 (cone_pderiv hP none) h

private lemma lift_solution_through_map (hS : cone_jacobian_condition G) {Q : System} {X : transcendence_cone_data n} {M : Type} [Field M]
    [CharZero M] (θ : X.K → M) (x : Fin Q.N → X.K) {g s₁ : ℕ} (hQ : Q.has_nat_size g) (hL : Q.entropy_admissibility) (hn : n ≤ g)
    (existence_special_eigenvector : Q.is_cone_point (θ ∘ x))
    (im_eq_neg_c_sq : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, bounded_height_number_field_structure g P ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (θ (x p)) (θ ∘ X.τ)) (pderiv none P) ≠ 0)
    (hg : G g ≤ s₁) (hlift : ∀ y, bounded_dependence_with_constant s₁ (θ ∘ X.τ) y → ∃ a, bounded_dependence_with_constant s₁ X.τ a ∧ θ a = y)
    {S : Fin Q.r} {b : Fin Q.N ⊕ Fin Q.A → M} (hb : Q.valid_transition (θ ∘ x) S b) :
    ∃ c : Fin Q.N ⊕ Fin Q.A → X.K, (∀ l, bounded_dependence_with_constant s₁ X.τ (c l)) ∧ θ ∘ c = b := by
  have hsize := hS g n Q M (θ ∘ X.τ) (θ ∘ x) hQ hL hn existence_special_eigenvector im_eq_neg_c_sq S b hb
  choose c hc hθ using fun l => hlift (b l) (evaluation_divisibility_monotone hg (hsize l))
  exact ⟨c, hc, funext hθ⟩

private lemma system_condition_preserved_under_ring_hom_cone_fundamental_theory {K M : Type} [Field K] [Field M] {Q : System} (ρ : K →+* M) (x : Fin Q.N → K)
    {S : Fin Q.r} {c : Fin Q.N ⊕ Fin Q.A → K} {b : Fin Q.N ⊕ Fin Q.A → M} (hc : ρ ∘ c = b)
    (h : Q.valid_transition (ρ ∘ x) S b) : Q.valid_transition x S c := by
  intro i
  apply ρ.injective
  rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems, map_zero, Sum.comp_elim, hc]
  exact h i

private lemma p_map_decomposition {K M : Type} {N A r : ℕ} (θ : K → M) (w : Fin r × (Fin N → M)) {b : Fin A → M}
    {c : Fin N ⊕ Fin A → K} (hc : θ ∘ c = Sum.elim w.2 b) : w = (w.1, θ ∘ (c ∘ Sum.inl)) :=
  Prod.ext rfl (funext fun p => (congrFun hc (Sum.inl p)).symm)

private lemma exists_rational_root {K M : Type} [Field K] [Field M] [IsAlgClosed M] (ρ : K →+* M) {t : Fin n → K} {u : K}
    {g k : ℕ} (hk : 0 < k) (hu : bounded_dependence_with_constant g t u) : ∃ y : M, y ^ k = ρ u ∧ bounded_dependence_with_constant (g + g * k) (ρ ∘ t) y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (ρ u) hk
  obtain ⟨H, hH, hb, hz⟩ := hu
  let f : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ := fun o => o.elim (X none ^ k) fun l => X (some l)
  have hf : ∀ {R : Type} [CommRing R] (v : R) (t' : Fin n → R),
      aeval (fun o : Option (Fin n) => o.elim v t') (aeval f H) =
        aeval (fun o : Option (Fin n) => o.elim (v ^ k) t') H := by
    intro R _ v t'
    rw [comp_aeval_apply]
    exact congrArg (fun φ : Option (Fin n) → R => aeval φ H) (funext fun o => by cases o <;> simp [f])
  refine ⟨y, hy, aeval f H, fun h => hH ?_, cone_aeval hb f ?_, ?_⟩
  · apply MvPolynomial.funext
    intro v
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((v none : ℤ) : ℂ) hk
    have h' := hf c fun l => ((v (some l) : ℤ) : ℂ)
    rw [h, map_zero, hc] at h'
    have frame_derivative_formula : (fun o : Option (Fin n) => o.elim ((v none : ℤ) : ℂ) fun l => ((v (some l) : ℤ) : ℂ)) =
        (Int.castRingHom ℂ) ∘ v := by
      funext o
      cases o <;> rfl
    rw [frame_derivative_formula, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems] at h'
    rw [map_zero, ← coe_aeval_eq_eval]
    have h'' := h'.symm
    rw [eq_intCast] at h''
    exact_mod_cast h''
  · rintro (_ | l)
    · simpa [f] using height_pow_number_field_approximation_and_witt_vectors (degree_of_variable (none : Option (Fin n))) k
    · exact poly_degree_monotone_algebraic_independence_bounding hk (degree_of_variable _)
  · rw [hf, hy, option_elim_compose_cone_fundamental_theory, ← ring_hom_commutes_with_aeval_adic_valuation_main_theorems, hz, map_zero]

private lemma finite_set_cardinality_bound_cone_fundamental_theory {K : Type} {N r : ℕ} {T : Set K} (hT : T.Finite) {F : Set (Fin r × (Fin N → K))}
    (hF : ∀ w ∈ F, ∀ p, w.2 p ∈ T) : F.encard ≤ ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
  classical
  let B : Finset (Fin r × (Fin N → K)) := Finset.univ ×ˢ Fintype.piFinset fun _ => hT.toFinset
  have hsub : F ⊆ (B : Set (Fin r × (Fin N → K))) := by
    intro w hw
    simp only [B, Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and, Finset.mem_coe,
      Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact hF w hw
  calc F.encard ≤ (B : Set (Fin r × (Fin N → K))).encard := Set.encard_le_encard hsub
    _ = ((r * T.ncard ^ N : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Set.ncard_eq_toFinset_card T hT]
      simp [B, Finset.card_product, Fintype.card_piFinset]
end

theorem main_cone_theorem_cone_fundamental_theory_3 : cone_property_6 := by
  intro G G' hG h_intro_107 hC hV hS s
  have hg := hG.1
  have is_match_at : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => iterate_monotone_teichmuller_lift_construction_3 hg h le_rfl
  have hs : ∀ i, s ≤ G^[i] s := fun i => is_match_at (Nat.zero_le i)
  have hsG : s + 2 ≤ G s := lift_growth_lower_bound_height_bound_implication_chain hg s
  have hlift : ∀ {i y : ℕ}, y ≤ G^[i] s → i ≤ 99 → y ≤ G' s := fun h hi => (h.trans (is_match_at hi)).trans (hG.2 s)
  refine ⟨G^[4] s, ?_, hlift le_rfl (by norm_num), ?_⟩
  · have one_minus_s_sq : G^[1] s ≤ G^[4] s := is_match_at (by norm_num)
    change s + 2 ≤ G^[1] s at hsG
    omega
  intro n Q X E _ _ z x hQ hL hn hx hgen h_gen_3 h_l_zero existence_special_eigenvector
  have h_ratio_well_def : ∀ {e : ℕ}, e ≤ G^[5] s → X.good_hypothesis z e := fun h => cone_vanishing_at_smaller_exponent (hlift h (by norm_num)) hgen
  have hN : Q.N ≤ s := hx.1
  have hxs : ∀ p, bounded_dependence_with_constant s X.τ (x p) := hx.2
  have hQs : 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s := hQ.1
  have h_two_g_le_iter : 2 * G s ≤ G^[2] s := by
    have := (iterate_sum_product_power_bound hg (i := 1) (b := s) (x := G s) (y := G s) le_rfl le_rfl).1
    simpa [two_mul] using this
  have h_iso : G (G s) ≤ G^[4] s := is_match_at (i := 2) (by norm_num)
  have hVs := valuation_commutes_with_aeval_algebraic_independence_derivations_2 hV hn (h_ratio_well_def (is_match_at (i := 1) (by norm_num))) hxs
  have h_frame_sat : Q.is_cone_point x := by
    obtain ⟨h0, l, hl⟩ := existence_special_eigenvector
    refine ⟨fun i => (hVs (Q.eqn i)).2 (hQ.2 i).1 (h0 i), l, fun h => hl ?_⟩
    rw [← (hVs _).1, h, val_zero_cone_fundamental_theory]
  have im_eq_neg_c_sq : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, bounded_height_number_field_structure (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) X.τ) (pderiv none P) ≠ 0 :=
    fun p => h_intro_107.2.2.2.2.2.2.1 X.cone_mk s (x p) (hxs p)
  have h_bounded_height_exists : ∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, bounded_height_number_field_structure (G s) P ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (z.val (x p)) (z.val ∘ X.τ)) (pderiv none P) ≠ 0 := by
    intro p
    obtain ⟨P, hb, h0, h1⟩ := im_eq_neg_c_sq p
    exact ⟨P, hb, valuation_preserves_vanishing_with_derivative hV (by omega) (by omega)
      (h_ratio_well_def ((G_apply_iterate_bound hg h_two_g_le_iter).trans (is_match_at (by norm_num)))) (evaluation_divisibility_monotone (by omega) (hxs p)) hb h0 h1⟩
  have term_gekrqf : Q.has_nat_size (G s) := size_monotone_inductive_step_arithmetic (by omega) hQ
  have cont_diff_composed : n ≤ G s := by omega
  have group_convolution_form : ∀ S c, Q.valid_transition x S c → ∀ l, bounded_dependence_with_constant (G^[2] s) X.τ (c l) :=
    fun S c h => hS (G s) n Q X.K X.τ x term_gekrqf hL cont_diff_composed h_frame_sat im_eq_neg_c_sq S c h
  refine ⟨h_frame_sat, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := lift_solution_through_map hS ρ x term_gekrqf hL cont_diff_composed (solution_ring_hom_map ρ h_frame_sat)
      (fun p => let ⟨P, hP, h0, h1⟩ := im_eq_neg_c_sq p; ⟨P, hP, aeval_preserved_under_ring_hom ρ h0 h1⟩) h_iso
      (fun y hy => h_gen_3 L' ρ y hy) hb
    refine ⟨(w.1, c ∘ Sum.inl), ⟨c ∘ Sum.inr, ?_⟩, p_map_decomposition ρ w hc⟩
    exact system_condition_preserved_under_ring_hom_cone_fundamental_theory ρ x (by rw [Sum.elim_comp_inl_inr]; exact hc) hb
  ·
    intro L' _ ρ w ⟨b, hb⟩
    have : CharZero L' := charZero_of_injective_ringHom ρ.injective
    obtain ⟨c, -, hc⟩ := lift_solution_through_map hS (ρ ∘ z.val) x term_gekrqf hL cont_diff_composed (solution_ring_hom_map ρ existence_special_eigenvector)
      (fun p => let ⟨P, hP, h0, h1⟩ := h_bounded_height_exists p; ⟨P, hP, aeval_preserved_under_ring_hom ρ h0 h1⟩) h_iso
      (fun y hy => h_l_zero L' ρ y hy) hb
    refine ⟨(w.1, z.val ∘ (c ∘ Sum.inl)), ⟨z.val ∘ (c ∘ Sum.inr), ?_⟩, p_map_decomposition (ρ ∘ z.val) w hc⟩
    refine system_condition_preserved_under_ring_hom_cone_fundamental_theory ρ (z.val ∘ x) ?_ hb
    rw [← Sum.comp_elim, Sum.elim_comp_inl_inr]
    exact hc
  ·
    have hn2 : Fintype.card X.cone_mk.τ ≤ G^[2] s := by
      show Fintype.card (Fin n) ≤ G^[2] s
      rw [Fintype.card_fin]; exact hn.trans (hs 2)
    obtain ⟨hfin, hcard⟩ := hC X.cone_mk (G^[2] s) hn2
    refine (finite_set_cardinality_bound_cone_fundamental_theory hfin fun w hw p => ?_).trans ?_
    · obtain ⟨b, hb⟩ := hw
      exact group_convolution_form w.1 _ hb (Sum.inl p)
    have h3 : G (G^[2] s) ≤ G^[3] s := G_apply_iterate_bound hg le_rfl
    have house_pow_le_pow_house : {f | bounded_dependence_with_constant (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G^[4] s :=
      (Nat.pow_le_pow_left (hcard.trans h3) _).trans (iterate_sum_product_power_bound hg le_rfl (hN.trans (hs 3))).2.2
    have hmul : Q.r * {f | bounded_dependence_with_constant (G^[2] s) X.τ f}.ncard ^ Q.N ≤ G' s :=
      hlift (iterate_sum_product_power_bound hg (i := 4) ((by omega : Q.r ≤ s).trans (hs 4)) house_pow_le_pow_house).2.1 (by norm_num)
    exact_mod_cast hmul
  ·
    ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨c, hcs, hc⟩ := lift_solution_through_map hS z.val x term_gekrqf hL cont_diff_composed existence_special_eigenvector h_bounded_height_exists h_iso
        (fun y hy => h_l_zero E (RingHom.id E) y hy) hb
      refine ⟨(S, c ∘ Sum.inl), ⟨c ∘ Sum.inr, fun i => ?_⟩, (p_map_decomposition z.val (S, w) hc).symm⟩
      have hw : ∀ l, bounded_dependence_with_constant (G^[4] s) X.τ (Sum.elim x c l) := by
        rintro (p | l)
        · exact evaluation_divisibility_monotone (hs 4) (hxs p)
        · exact hcs l
      have hV4 := valuation_commutes_with_aeval_algebraic_independence_derivations_2 hV (hn.trans (hs 4)) (h_ratio_well_def (G_apply_iterate_bound hg le_rfl)) hw (Q.constrained_kernel_image_submodule S i)
      rw [Sum.elim_comp_inl_inr]
      refine hV4.2 (poly_degree_monotone_algebraic_independence_bounding (hs 4) ((hQ.2 i).2 S).1) ?_
      rw [Sum.comp_elim, hc]
      exact hb i
    · rintro ⟨⟨S', w'⟩, ⟨b, hb⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      refine ⟨z.val ∘ b, fun i => ?_⟩
      have hw : ∀ l, bounded_dependence_with_constant (G^[2] s) X.τ (Sum.elim x (Sum.elim w' b) l) := by
        rintro (p | l)
        · exact evaluation_divisibility_monotone (hs 2) (hxs p)
        · exact group_convolution_form S' _ hb l
      have hV2 := valuation_commutes_with_aeval_algebraic_independence_derivations_2 hV (hn.trans (hs 2)) (h_ratio_well_def ((G_apply_iterate_bound hg (i := 2) le_rfl).trans (is_match_at (by norm_num)))) hw
        (Q.constrained_kernel_image_submodule S' i)
      simp only [Sum.comp_elim] at hV2
      rw [← hV2.1, hb i, val_zero_cone_fundamental_theory]
  ·
    rintro w ⟨b, hb⟩
    have hw : ∀ p, bounded_dependence_with_constant (G^[2] s) X.τ (w.2 p) := fun p => group_convolution_form w.1 _ hb (Sum.inl p)
    refine ⟨⟨hN.trans (hs 4), fun p => evaluation_divisibility_monotone (is_match_at (by norm_num)) (hw p)⟩, ?_⟩
    intro p hp
    have hpos : 0 < Q.wt p := hL.weights.2.2 p hp
    have hdvd : Q.wt p ∣ (Q.W : ℤ) := hL.weights.2.1 p hpos.ne'
    have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by have := hL.weights.1; omega) hdvd
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Q.wt p = k := ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
    have transition_matrix_existence : 0 < k := by omega
    have homomorphism_lift_via_surjection : k ≤ G^[2] s := (by omega : k ≤ s).trans (hs 2)
    let ρ := algebraMap X.K (AlgebraicClosure X.K)
    obtain ⟨y, hy, unique_derivation_implies_homogeneous_irreducibility⟩ := exists_rational_root ρ transition_matrix_existence (hw p)
    have main_conjunction_third_group_holds : G^[2] s * k ≤ G^[3] s := (iterate_sum_product_power_bound hg (i := 2) le_rfl homomorphism_lift_via_surjection).2.1
    have hbound : G^[2] s + G^[2] s * k ≤ G^[4] s := (iterate_sum_product_power_bound hg (i := 3) (is_match_at (by norm_num)) main_conjunction_third_group_holds).1
    obtain ⟨a, ha, h_tsupport_subset_2⟩ := h_gen_3 (AlgebraicClosure X.K) ρ y (evaluation_divisibility_monotone hbound unique_derivation_implies_homogeneous_irreducibility)
    refine ⟨a, ha, ?_⟩
    rw [hk, zpow_natCast]
    apply ρ.injective
    rw [map_pow]
    exact (congrArg (· ^ k) h_tsupport_subset_2).trans hy

end bounded_height_framework.height_bound_conjectures_2.Cone
