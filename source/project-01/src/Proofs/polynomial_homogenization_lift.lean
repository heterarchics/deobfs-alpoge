module
public import Proofs.poly_variable_lift
public import Proofs.fast_growing_iterate_bounds
public import Proofs.poly_coefficient_norms
public import Proofs.number_field_height_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure NumberField Height Module Fintype

theorem derivation_commutes_with_aeval {K ι : Type} [Field K] [CharZero K] [Fintype ι] (D : Derivation ℚ K K) (w : ι → K)
    (P : MvPolynomial ι ℤ) : D (aeval w P) = ∑ j, aeval w (pderiv j P) * D (w j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : aeval w (C a : MvPolynomial ι ℤ) = algebraMap ℚ K a := by simp
    simp [this, Derivation.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Pi.single_apply, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [mul_comm, mul_left_comm, add_comm]

theorem homogeneous_implies_weighted_homogeneous_polynomial_homogenization_lift {ι : Type} (β : ι → Unit) {ρ : MvPolynomial ι ℤ} {k : ℕ}
    (h : ρ.IsHomogeneous k) : ρ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (fun _ => k) := by
  intro d hd
  have h1 : (Finsupp.weight (1 : ι → ℕ)) d = k := h hd
  funext u
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) u]

theorem weighted_homogeneous_implies_homogeneous_polynomial_homogenization_lift {ι : Type} (β : ι → Unit) {H : MvPolynomial ι ℤ} {k : Unit → ℕ}
    (h : H.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) : H.IsHomogeneous (k ()) := by
  intro d hd
  have h1 := congrFun (h hd) ()
  rw [← h1, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Subsingleton.elim (β i) ()]

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) :
    bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem approx_bound_monotone_degree {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, h0, hb, ratio_le_sum_cross⟩ := hx
  exact ⟨H, h0, poly_degree_monotone_algebraic_independence_bounding h hb, ratio_le_sum_cross⟩

theorem determinant_algebra_map_compatibility {τ θ L L' : Type} [Fintype τ] [DecidableEq τ] [Field L] [Field L'] [Algebra L L']
    (x : θ → L') (v : τ → θ → L') (u : Option τ → θ → L) (c : τ → L)
    (h1 : ∀ t j, v t j = algebraMap L L' (u (some t) j))
    (h2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, c t * u (some t) j)) (I : Option τ → θ) :
    gauss_norm x v I = algebraMap L L' (Matrix.of fun s t => u s (I t)).det := by
  classical
  let N : Matrix (Option τ) (Option τ) L := Matrix.of fun s t => u s (I t)
  have hM : (Matrix.of fun s t : Option τ => s.elim x v (I t)) =
      (algebraMap L L').mapMatrix (N.updateRow none (∑ k, (Option.elim k 1 c) • N k)) := by
    ext s t
    cases s with
    | none => simp [N, h2, Fintype.sum_option, Matrix.updateRow_self, Finset.sum_apply]
    | some t' => simp [N, h1, Matrix.updateRow_ne]
  rw [gauss_norm, hM, ← RingHom.map_det, Matrix.det_updateRow_sum]
  simp [N]

theorem main_result_dual_derivations_frobenius (hH : variable_substitution_lift) (hD : option_variable_elimination) : polynomial_homogenization_lift := by
  classical
  intro G G' hL hT hS s θ _ E _ L L' _ _ _ _ _ w a₀ T shift_deriv y v total_coeff_degree hgen
  have hG : good_basis_data G := hL.1
  have h_invariant_4 : size_bound_class.finite_dg_structure G := hT.1.1.2.2.2.2.2.2.1
  have h_valuation_norm : size_bound_class.commutator_in_span G := hT.1.1.2.2.2.2.2.2.2.2.1
  set x : θ → L' := algebraMap L L' ∘ y with hx
  have hinj : Function.Injective (algebraMap L L') := (algebraMap L L').injective
  have halg : ∀ (ι : Type) (z : ι → L) (q : MvPolynomial ι ℤ),
      aeval (algebraMap L L' ∘ z) q = algebraMap L L' (aeval z q) := fun _ z q => aeval_algebraMap_apply L' z q
  have spec : ∀ f : MvPolynomial (θ ⊕ E.τ × θ) ℤ, aeval (Sum.elim w fun q => shift_deriv q.1 (w q.2)) f = 0 →
      aeval (Sum.elim x fun q => v q.1 q.2) f = 0 := hgen.evaluation_ratio_identity
  have struct_equiv_sub : zero_preserving_map w x := by
    intro f hf
    have := spec (rename Sum.inl f) (by rw [aeval_rename]; simpa using hf)
    rw [aeval_rename] at this
    simpa using this
  have h_aeval_zero_8 : ∀ f : MvPolynomial θ ℤ, aeval w f = 0 → aeval y f = 0 := by
    intro f hf
    apply hinj
    rw [← halg, map_zero]
    exact struct_equiv_sub f hf
  have h_tendsto_3 : ∀ t, w (T t) = E.y t := fun t => congrFun hgen.free t
  have ha₀ : y a₀ = 1 := by
    have := h_aeval_zero_8 (X a₀ - 1) (by simp [hgen.one])
    simpa [sub_eq_zero] using this
  have injective_t : Function.Injective T := by
    have : Function.Injective (w ∘ T) := by rw [hgen.free]; exact E.indep.injective
    exact this.of_comp
  have h_t_ne_a0 : ∀ t, T t ≠ a₀ := by
    intro t h
    apply E.indep.transcendental t
    rw [← h_tendsto_3 t, h, hgen.one]
    exact isAlgebraic_one
  let ν : Type := {l : θ // l ≠ a₀ ∧ ∀ t, T t ≠ l}
  let f : Option E.τ ⊕ ν → θ := Sum.elim (fun o => o.elim a₀ T) Subtype.val
  have hfi : Function.Injective f := by
    rintro ((_ | t) | l) ((_ | t') | l') h <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Option.elim] at h
    · rfl
    · exact absurd h.symm (h_t_ne_a0 t')
    · exact absurd h.symm l'.2.1
    · exact absurd h (h_t_ne_a0 t)
    · rw [injective_t h]
    · exact absurd h (l'.2.2 t)
    · exact absurd h l.2.1
    · exact absurd h.symm (l.2.2 t')
    · rw [Subtype.ext h]
  have bilinear_form_sub_left : Function.Surjective f := by
    intro j
    by_cases hj : j = a₀
    · exact ⟨.inl none, hj.symm⟩
    by_cases ht : ∃ t, T t = j
    · obtain ⟨t, rfl⟩ := ht
      exact ⟨.inl (some t), rfl⟩
    · exact ⟨.inr ⟨j, hj, fun t h => ht ⟨t, h⟩⟩, rfl⟩
  let e : Option E.τ ⊕ ν ≃ θ := Equiv.ofBijective f ⟨hfi, bilinear_form_sub_left⟩
  choose P hPb hP0 hP1 using fun l : ν => h_invariant_4 E s (w l.1) (hgen.fg_implies_finite_span.2.2 l.1)
  let c : ν → Option E.τ → θ := fun l o => o.elim l.1 T
  have hwc : ∀ l : ν, (fun o : Option E.τ => o.elim (w l.1) E.y) = w ∘ c l := by
    intro l; funext o; cases o <;> simp [c, h_tendsto_3]
  have h_deriv_approx : ∀ l, aeval (y ∘ c l) (P l) = 0 := by
    intro l
    have := h_aeval_zero_8 (rename (c l) (P l)) (by rw [aeval_rename, ← hwc]; exact hP0 l)
    rwa [aeval_rename] at this

  have cons_le_sum_pairs : ∀ t, v t a₀ = 0 := by
    intro t
    have := spec (X (.inr (t, a₀))) (by simp [hgen.one])
    simpa using this
  have h_intro_107 : ∀ t t', v t (T t') = if t = t' then 1 else 0 := by
    intro t t'
    have := spec (X (.inr (t, T t')) - if t = t' then 1 else 0)
      (by split_ifs with h <;> simp [h_tendsto_3, hgen.dual, h])
    split_ifs at this ⊢ with h <;> simpa [sub_eq_zero] using this
  have hchain : ∀ (l : ν) t, aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
      aeval (x ∘ c l) (pderiv (some t) (P l)) = 0 := by
    intro l t
    have := spec (∑ o, rename (Sum.inl ∘ c l) (pderiv o (P l)) * X (.inr (t, c l o))) (by
      have h0 := derivation_commutes_with_aeval (shift_deriv t) (w ∘ c l) (P l)
      rw [← hwc, hP0 l, map_zero] at h0
      simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine (Finset.sum_congr rfl fun o _ => ?_).trans h0.symm
      rw [hwc l]
      rfl)
    rw [map_sum, Fintype.sum_option] at this
    simp only [map_mul, aeval_rename, aeval_X, Sum.elim_inr] at this
    have h_pderiv_expr : aeval (x ∘ c l) (pderiv none (P l)) * v t l.1 +
        ∑ t', aeval (x ∘ c l) (pderiv (some t') (P l)) * v t (T t') = 0 := this
    simp only [h_intro_107, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h_pderiv_expr
    exact h_pderiv_expr

  have hyc : ∀ l : ν, x ∘ c l = algebraMap L L' ∘ (y ∘ c l) := fun _ => rfl
  by_cases hz : ∃ l : ν, aeval (y ∘ c l) (pderiv none (P l)) = 0
  ·
    obtain ⟨l, hl⟩ := hz
    have hb : bounded_height_number_field_conditions (2 * G s) (rename (c l) (pderiv none (P l))) :=
      (bounded_poly_closure_properties_holds _ _ (2 * G s) 0 (pderiv none (P l)) 0).2.2.2.2.2.2.2.2.2.1
        ((bounded_poly_closure_properties_holds _ θ (G s) 0 (P l) 0).2.2.2.2.2.2.2.2.1 (hPb l) none) (c l)
    have hsG : s ≤ 2 * G s := by have := hG.B_lt_C s; omega
    obtain ⟨H, h_alg_indep_apply, h_second_component_25, aeval_vanishes_2⟩ := h_valuation_norm E (2 * G s) θ w T (rename (c l) (pderiv none (P l))) hgen.free
      (fun j => approx_bound_monotone_degree hsG (hgen.fg_implies_finite_span.2.2 j)) hb (by rw [aeval_rename, ← hwc]; exact hP1 l)
    have h1 := aeval_vanishes_2 L' x struct_equiv_sub (by rw [aeval_rename, hyc, halg, hl, map_zero])
    left
    refine ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding ?_ h_second_component_25, ?_⟩
    · have h2 : 2 * G s ≤ G^[2] s := hG.valuation_mul_mono (i := 1) (by simpa using (hG.g_lower_bound_linear s).trans' (by omega))
        (by simp)
      exact hL.le (hG.iterate_bound_apply_g h2) (by norm_num)
    · apply hinj
      rw [map_zero, ← halg]
      exact h1
  push_neg at hz

  let φ : ν → Option E.τ → Option E.τ ⊕ ν := fun l o => o.elim (.inr l) fun t => .inl (some t)
  have h_phi_2 : ∀ l, Function.Injective (φ l) := by
    intro l
    rintro (_ | t) (_ | t') h <;> simp [φ] at h ⊢
    exact h
  have hφa : ∀ l k, φ l k ≠ .inl none := by intro l k; cases k <;> simp [φ]
  choose ρ h_rho_prop_3 h_choose_11 h_choose_16 h_prop_3 forall_mv_poly_2 using fun l => hH (Option E.τ) (Option E.τ ⊕ ν) (φ l) (.inl none)
    (h_phi_2 l) (hφa l) (G s) (P l) (hPb l)
  let x' : Option E.τ ⊕ ν → L := y ∘ f
  have x_inl_eq_one : x' (.inl none) = 1 := ha₀
  have compose_eq : ∀ l, x' ∘ φ l = y ∘ c l := by intro l; funext o; cases o <;> rfl
  have h_delta_bound_7 : ∀ l, aeval x' (ρ l) = 0 := fun l => by rw [((forall_mv_poly_2 l) L x' x_inl_eq_one).1, compose_eq, h_deriv_approx]
  have h_rho_cond : ∀ l k, aeval x' (pderiv (φ l k) (ρ l)) = aeval (y ∘ c l) (pderiv k (P l)) := fun l k => by
    rw [((forall_mv_poly_2 l) L x' x_inl_eq_one).2, compose_eq]
  have h_pderiv_zero : ∀ i l : ν, l ≠ i → pderiv (.inr l) (ρ i) = 0 := by
    intro i l hl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    rcases h_prop_3 i _ hm with h | ⟨k, hk⟩
    · simp at h
    · cases k with
      | none => exact hl (Sum.inr_injective hk).symm
      | some t => simp [φ] at hk
  have hd : ∀ l, aeval x' (pderiv (.inr l) (ρ l)) ≠ 0 := fun l => by
    have := h_rho_cond l none; simp only [φ, Option.elim] at this; rw [this]; exact hz l
  let v'' : Option E.τ → Option E.τ ⊕ ν → L := fun s' => Sum.elim (fun t => if s' = t then 1 else 0)
    fun l => -aeval x' (pderiv (.inl s') (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))
  have det_ratio_eq : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    have : (Matrix.of fun i j : ν => aeval x' (pderiv (.inr j) (ρ i))) =
        Matrix.diagonal fun l => aeval x' (pderiv (.inr l) (ρ l)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, h_pderiv_zero i j (Ne.symm hij), map_zero]
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun l _ => hd l
  have htan : ∀ s' i, ∑ j, v'' s' j * aeval x' (pderiv j (ρ i)) = 0 := by
    intro s' i
    rw [Fintype.sum_sum_type]
    simp only [v'', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [h_pderiv_zero i l hl, map_zero, mul_zero]) (by simp)]
    field_simp [hd i]
    ring
  have hcard : Fintype.card (Option E.τ ⊕ ν) ≤ 2 ^ G s := by
    rw [Fintype.card_congr e]
    exact hgen.fg_implies_finite_span.2.1.trans ((hG.B_lt_C s).le.trans Nat.lt_two_pow_self.le)
  have h_j_bound_4 : ∀ l, elimination_height_bounds.choice_admissibility (fun _ : Option E.τ ⊕ ν => ()) (2 ^ G s) (ρ l) := fun l =>
    ⟨⟨_, homogeneous_implies_weighted_homogeneous_polynomial_homogenization_lift _ (h_rho_prop_3 l).choose_spec⟩, (h_choose_11 l).trans Nat.lt_two_pow_self.le,
      h_choose_16 l⟩
  have hres := hS (finrank ℚ L) (2 ^ G s) (Option E.τ) ν Unit (fun _ => ()) ρ hcard h_j_bound_4 L rfl x' v'' h_delta_bound_7 det_ratio_eq
    (fun _ _ => rfl) htan

  have hn2 : 2 ^ G s ≤ G^[2] s := hG.two_pow_le_V_pow (i := 1) (by simp)
  have hnd : 2 ^ G s + finrank ℚ L ≤ G^[3] s :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hn2 (total_coeff_degree.trans (hG.iterate_G_ge_b 2 s))
  have hC : G (2 ^ G s + finrank ℚ L) ≤ G^[4] s := hG.iterate_bound_apply_g hnd
  rcases hres with ⟨H, h_alg_indep_apply, hHs, h_remaining_23⟩ | hbound
  ·
    obtain ⟨H', height_pos_x, h_exists_hom, hd_remainder⟩ := hD E.τ _ _ H h_alg_indep_apply (weighted_homogeneous_implies_homogeneous_polynomial_homogenization_lift _ hHs.1.choose_spec) hHs.2.1 hHs.2.2
    left
    refine ⟨H', height_pos_x, poly_degree_monotone_algebraic_independence_bounding ?_ h_exists_hom, ?_⟩
    · have h5 : G (2 ^ G s + finrank ℚ L) + 1 ≤ G^[5] s := hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hC (by have := hG.iterate_G_sum_bound 4 s; omega)
      have h_rank_bound_2 : Fintype.card E.τ + 2 ≤ G^[5] s :=
        hG.up (i := 1) (by simpa using (hG.g_lower_bound_linear s).trans' (by have := hgen.fg_implies_finite_span.1; omega)) (by norm_num)
      exact hL.le (hG.two_pow_q_le_C h5 h_rank_bound_2) (by norm_num)
    · rw [← hd_remainder]
      have hxo : (fun o : Option E.τ => o.elim 1 (y ∘ T)) = x' ∘ Sum.inl := by
        funext o
        cases o with
        | none => exact x_inl_eq_one.symm
        | some t => rfl
      rw [hxo]
      exact h_remaining_23
  right

  have hv1 : ∀ t p, v t (f p) = algebraMap L L' (v'' (some t) p) := by
    intro t p
    rcases p with (_ | t') | l
    · simp [f, v'', cons_le_sum_pairs]
    · simp only [f, v'', Sum.elim_inl, Option.elim, h_intro_107, Option.some.injEq]
      split_ifs <;> simp
    · have h1 := h_rho_cond l (some t); simp only [φ, Option.elim] at h1
      have h2 := h_rho_cond l none; simp only [φ, Option.elim] at h2
      have hc := hchain l t
      rw [hyc l, halg, halg] at hc
      have ha : algebraMap L L' (aeval (y ∘ c l) (pderiv none (P l))) ≠ 0 :=
        (map_ne_zero (algebraMap L L')).mpr (hz l)
      simp only [f, v'', Sum.elim_inr, h1, h2, map_div₀, map_neg]
      field_simp
      linear_combination hc
  have global_presentation_existence_conjecture_trivial : ∀ p, x (f p) = algebraMap L L' (v'' none p + ∑ t, y (T t) * v'' (some t) p) := by
    intro p
    rcases p with (_ | t') | l
    · simp [f, v'', hx, ha₀]
    · simp [f, v'', hx]
    · have h_sum_x_mul_pderiv := congrArg (aeval x') (h_rho_prop_3 l).choose_spec.sum_X_mul_pderiv
      simp only [map_sum, map_mul, aeval_X, map_nsmul, h_delta_bound_7 l, smul_zero] at h_sum_x_mul_pderiv
      rw [Fintype.sum_sum_type, Fintype.sum_option, Finset.sum_eq_single l
        (fun l' _ hl' => by rw [h_pderiv_zero l l' hl', map_zero, mul_zero]) (by simp)] at h_sum_x_mul_pderiv
      have aeval_pderiv_sum : aeval x' (pderiv (.inl none) (ρ l)) +
          ∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l)) +
            y l.1 * aeval x' (pderiv (.inr l) (ρ l)) = 0 := by
        have := h_sum_x_mul_pderiv; rw [x_inl_eq_one, one_mul] at this; exact this
      have hsum : ∑ t, y (T t) * (-aeval x' (pderiv (.inl (some t)) (ρ l)) / aeval x' (pderiv (.inr l) (ρ l))) =
          -(∑ t, y (T t) * aeval x' (pderiv (.inl (some t)) (ρ l))) / aeval x' (pderiv (.inr l) (ρ l)) := by
        rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp only [f, v'', Sum.elim_inr, hx, Function.comp_apply]
      congr 1
      rw [hsum]
      field_simp [hd l]
      linear_combination aeval_pderiv_sum

  let u : Option E.τ → θ → L := fun s' j => v'' s' (e.symm j)
  have hfe : ∀ j, f (e.symm j) = j := fun j => e.apply_symm_apply j
  have hu1 : ∀ t j, v t j = algebraMap L L' (u (some t) j) := fun t j => by
    have := hv1 t (e.symm j); rwa [hfe] at this
  have hu2 : ∀ j, x j = algebraMap L L' (u none j + ∑ t, (y ∘ T) t * u (some t) j) := fun j => by
    have := global_presentation_existence_conjecture_trivial (e.symm j); rwa [hfe] at this
  let equiv_via_e6 : (Option E.τ → θ) ≃
      {I : Option E.τ → Option E.τ ⊕ ν // (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} :=
    (Equiv.arrowCongr (Equiv.refl _) e.symm).trans
      (Equiv.subtypeUnivEquiv (p := fun I : Option E.τ → Option E.τ ⊕ ν =>
        (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)) fun _ => rfl).symm
  have hg : gauss_norm x v = algebraMap L L' ∘ ((fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) ∘ equiv_via_e6) := by
    funext I
    rw [determinant_algebra_map_compatibility x v u (y ∘ T) hu1 hu2 I]
    rfl
  haveI : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hr : (finrank L L' : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := L) (M := L')).ne'
  have hrel : bounded_height_framework_2.gaussian_theta_transformations.normalized_log_height_gaussian_theta_transformations_3 L (gauss_norm x v) = logHeight (fun I : {I : Option E.τ → Option E.τ ⊕ ν //
      (fun _ => ()) ∘ I = (fun _ => ()) ∘ Sum.inl (β := ν)} => (Matrix.of fun s' t => v'' s' (I.1 t)).det) := by
    rw [bounded_height_framework_2.gaussian_theta_transformations.normalized_log_height_gaussian_theta_transformations_3, hg, bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.logHeight_extension_linear, logHeight_comp_equiv, mul_div_cancel_left₀ _ hr]
  have b_is_homogeneous : ∀ b, elimination_height_bounds.log_height_by_label (fun _ : Option E.τ ⊕ ν => ()) x' b = logHeight y := by
    intro b
    unfold elimination_height_bounds.log_height_by_label
    rw [show (fun l : {l : Option E.τ ⊕ ν // () = b} => x' l) =
      x' ∘ Equiv.subtypeUnivEquiv (p := fun l : Option E.τ ⊕ ν => () = b) (fun l => Subsingleton.elim _ _) from rfl, logHeight_comp_equiv,
      show x' = y ∘ e from rfl, logHeight_comp_equiv]
  simp only [b_is_homogeneous, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_unit, nsmul_eq_mul]
    at hbound
  rw [hrel]
  have hh : 0 ≤ logHeight y := logHeight_nonneg y
  have hsn : (s : ℝ) ≤ ((2 ^ G s : ℕ) : ℝ) := by
    exact_mod_cast ((hG.B_lt_C s).le.trans Nat.lt_two_pow_self.le)
  have hq : 1 / (((2 ^ G s : ℕ) : ℝ) + 1) * logHeight y ≤ 1 / ((s : ℝ) + 1) * logHeight y :=
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) (by linarith)) hh
  have galois_equivariance : (G (2 ^ G s + finrank ℚ L) : ℝ) ≤ G' s := by exact_mod_cast hL.le hC (by norm_num)
  push_cast at hbound hq
  nlinarith

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
