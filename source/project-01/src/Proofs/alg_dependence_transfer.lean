import Proofs.diophantine_dependence_transfer
import Proofs.substitution_height_bound
import Proofs.transcendence_valuation_bounds_2
import Proofs.transcendence_basis_transfer_7

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.Q
open MvPolynomial matrix_quadratic_form_bounds matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds Finset

theorem injective_ring_hom_zero {A B F : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [CommRing F] (ψ : B →+* F)
    (h : Function.Injective (ψ.comp (algebraMap A B))) {b : B} (hb : IsAlgebraic A b) (h0 : ψ b = 0) : b = 0 := by
  by_contra index_three
  obtain ⟨p, p0, hp⟩ := hb
  obtain ⟨q, e, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 0
  rw [e, map_mul, map_pow, map_zero, sub_zero, Polynomial.aeval_X, mul_eq_zero, or_iff_right (pow_ne_zero _ index_three),
    ← Polynomial.X_mul_divX_add q, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hp
  have := congrArg ψ hp
  rw [map_add, map_mul, h0, zero_mul, zero_add, map_zero ψ] at this
  rw [Polynomial.C_0, sub_zero, Polynomial.X_dvd_iff] at hq
  exact hq (h (this.trans (map_zero (ψ.comp (algebraMap A B))).symm))

theorem alg_indep_lift_zero {κ ι B : Type} [CommRing B] [IsDomain B] (ψ : B →+* ℂ) (ξ : κ → B) (j : ι → κ)
    (hi : AlgebraicIndependent ℚ fun i => ψ (ξ (j i)))
    (h : ∀ i, ∃ P : MvPolynomial (Option ι) ℤ, P ≠ 0 ∧ aeval (fun o => ξ (o.elim i j)) P = 0)
    (f : MvPolynomial κ ℤ) (hf : ψ (aeval ξ f) = 0) : aeval ξ f = 0 := by
  letI : Algebra (MvPolynomial ι ℤ) B := (aeval fun i => ξ (j i) : _ →ₐ[ℤ] B).toRingHom.toAlgebra
  have am : ∀ p, algebraMap (MvPolynomial ι ℤ) B p = aeval (fun i => ξ (j i)) p := fun _ => rfl
  have inj : Function.Injective (ψ.comp (algebraMap (MvPolynomial ι ℤ) B)) := by
    convert alg_indep_injective hi using 2
    exact MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp [am, eval_ring_hom_transcendence_valuation_bounds_3]
  refine injective_ring_hom_zero ψ inj ?_ hf
  have al : ∀ i, IsAlgebraic (MvPolynomial ι ℤ) (ξ i) := fun i => by
    obtain ⟨P, P0, hP⟩ := h i
    refine ⟨optionEquivLeft ℤ ι P, (map_ne_zero_iff _ (optionEquivLeft ℤ ι).injective).2 P0, Eq.trans ?_ hP⟩
    exact RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (Polynomial.aeval (ξ i)).toRingHom.comp (optionEquivLeft ℤ ι).toAlgHom.toRingHom)
      (g := (aeval (fun o : Option ι => ξ (o.elim i j)) : _ →ₐ[ℤ] B).toRingHom) (fun a => by simp)
      fun o => by cases o <;> simp [am]) P
  clear hf
  induction f using MvPolynomial.induction_on with
  | C a => simpa using isAlgebraic_int (R := MvPolynomial ι ℤ) (A := B) a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (al i)

theorem implies_algebraic_dependence_transfer_2 {σ : Type} {d L : ℕ} {p : MvPolynomial σ ℤ} (h : efficient_domain_existence.poly_bound_inductive d L p) : T_structure p d L := fun t ρ h1 h2 => by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2) (by positivity)))
  rw [efficient_domain_existence.edge_length, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [aeval_monomial, norm_mul, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, Finsupp.prod, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ∏ i ∈ m.support, ρ ^ m i := by
        simp only [norm_pow]
        gcongr with i
        exact h2 i
    _ ≤ ρ ^ d := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ h1 ((le_totalDegree hm).trans h.1)

theorem aeval_linear {σ : Type} {l : MvPolynomial σ ℤ} (hl : l ∈ Submodule.span ℤ (Set.range X)) {A : Type} [CommRing A]
    (c : A) (y z : σ → A) : aeval (fun i => c * y i - z i) l = c * aeval y l - aeval z l := by
  induction hl using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; simp
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | smul n a _ ha => rw [map_zsmul, map_zsmul, map_zsmul, ha]; simp only [zsmul_eq_mul]; ring

theorem step_indicator_diff_orthogonal_pair_lattice_steps (h0 : bottom_hereditary_and) (h3 : ideal_generation_bounds) {m r X Z N : ℕ} {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {S : Fin m → ℂ}
    {T : Fin r → L} {ξ : Fin m → L} {ev : integral_closure_with_rationals T →+* ℂ} (ex_mem_degree_sum : cone_data_transcendence_cone_existence S X Z T ξ ev N) (hX : 2 ≤ X) (x : Fin m → ℂ)
    (hx : ∀ f : MvPolynomial (Fin m) ℤ, T_structure f (9 * X ^ 3) (2 ^ (9 * X ^ 3)) → aeval ξ f = 0 → aeval x f = 0)
    (f : MvPolynomial (Fin m) ℤ) (hf : aeval ξ f = 0) : aeval x f = 0 := by
  classical
  by_contra hfx
  choose G ideal_dimension_formula G2 using ex_mem_degree_sum.poly
  obtain ⟨φ, hφ⟩ := (h0 _ L T ex_mem_degree_sum.basis ℂ).1 fun i => aeval x (G i)
  have theta_nonvanishing_bound : (N : L) ≠ 0 := Nat.cast_ne_zero.2 ex_mem_degree_sum.pos.ne'
  have height_bound_implications : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ex_mem_degree_sum.pos.ne'
  have := ex_mem_degree_sum.basis.isAlgebraic_field
  let sup_intermediate_field := IntermediateField.adjoin (kernel_sub T) (Set.range ξ)
  have : FiniteDimensional (kernel_sub T) sup_intermediate_field :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have mem : ∀ i, ξ i ∈ sup_intermediate_field := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have val_in_ring_of_int : ∀ (g : L ≃ₐ[kernel_sub T] L) i, g (ξ i) ∈ integral_closure_with_rationals T := fun g i => by
    have := mul_mem (mem_adjoin_of_ratCast T (N : ℚ)⁻¹) ((ex_mem_degree_sum.hs i).equiv_of_same_kernel g).val_in_ring_of_int
    rwa [map_mul, map_natCast, Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ theta_nonvanishing_bound] at this
  have ga : ∀ (g : L ≃ₐ[kernel_sub T] L) (p : MvPolynomial (Fin m) ℤ), g (aeval ξ p) = aeval (fun i => g (ξ i)) p :=
    fun g p => RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (g : L →+* L).comp (aeval ξ : _ →ₐ[ℤ] L).toRingHom) (g := (aeval (fun i => g (ξ i)) : _ →ₐ[ℤ] L).toRingHom)
      (fun a => by simp) fun i => by simp) p
  let pt : (sup_intermediate_field →ₐ[kernel_sub T] L) → Fin m → ℂ := fun e i => val φ (e ⟨ξ i, mem i⟩)
  obtain ⟨l, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T⟩ := efficient_domain_existence.greedy_exists (d := 1) (L := 1) (𝓔 := Set.range MvPolynomial.X)
    (by rintro _ ⟨i, rfl⟩; exact efficient_domain_existence.poly_bound_inductive.X i) (fun (e : {e // aeval (pt e) f = 0}) i => 1 * x i - pt e i)
    (fun e => by
      by_contra hh
      push Not at hh
      refine hfx (Eq.trans (congrArg (fun y => aeval y f) (funext fun i => ?_)) e.2)
      simpa [sub_eq_zero] using hh _ ⟨i, rfl⟩) univ
  have hc : (univ : Finset {e // aeval (pt e) f = 0}).card ≤ X :=
    (Fintype.card_subtype_le _).trans ((AlgHom.card (kernel_sub T) sup_intermediate_field L).le.trans ex_mem_degree_sum.rank)
  have torsion_bound_explicit : (X : ℝ) ≤ 2 ^ X := by exact_mod_cast Nat.lt_two_pow_self.le
  have period_matrix_col0 : (1 : ℝ) ≤ 2 ^ X := one_le_pow₀ one_le_two
  have cp_log_q_times_H1_pi_le_q_times : T_structure l 1 ((2 ^ X) ^ 2) := (implies_algebraic_dependence_transfer_2 sum_type_cardinality_bound).mono le_rfl (by
    rw [mul_one, Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.2 hc).trans torsion_bound_explicit) 2)
  have z0 : ∀ {A : Type} [CommRing A], aeval (fun _ => (0 : A)) l = 0 := fun {A} _ => by
    simpa using aeval_linear l1 (1 : A) (fun _ => 0) fun _ => 0
  have a_prime_decomposition : aeval (fun i => (N : L) * ξ i) l = N * aeval ξ l := by
    have := aeval_linear l1 (N : L) ξ fun _ => 0
    rwa [z0, sub_zero, funext fun i => sub_zero ((N : L) * ξ i)] at this
  have ha : lattice_reindexing_linear_maps T (N * aeval ξ l) X ((2 ^ X) ^ 3) := a_prime_decomposition ▸ (lattice_reindexing_linear_maps.comp cp_log_q_times_H1_pi_le_q_times period_matrix_col0 ex_mem_degree_sum.hs).mono (by omega) (le_of_eq (by ring))
  set a := (N : L) * aeval ξ l with ha_def
  have k_le_pred_submodule : a ∈ sup_intermediate_field := mul_mem (natCast_mem _ _) (aeval_in_over_ring sup_intermediate_field mem l)
  have hd : degree_2 T a ≤ X := by
    have := minpoly.natDegree_le (A := kernel_sub T) (⟨a, k_le_pred_submodule⟩ : sup_intermediate_field)
    rw [IntermediateField.minpoly_eq] at this
    exact this.trans ex_mem_degree_sum.rank
  obtain ⟨p, p1, p2, main_composite_result_height_bounds, primrec2_pair_fst⟩ := h3 _ L T ex_mem_degree_sum.basis a ha.1
  have ev_field_point_unit : ∀ {A : Type} [CommRing A] (y : Fin m → A), aeval y (∑ k ∈ range (degree_2 T a + 1),
      aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) = ∑ k ∈ range (degree_2 T a + 1),
        aeval (fun i => aeval y (G i)) (p.coeff k) * (N * aeval y l) ^ k := fun y => by
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_mul, ← AlgHom.comp_apply, comp_aeval]; simp
  have nd : (p.map (eval_ring_hom_transcendence_valuation_bounds_3 T)).natDegree = degree_2 T a := (p1.natDegree_map _).trans p2
  have co : ∀ k, (p.map (eval_ring_hom_transcendence_valuation_bounds_3 T)).coeff k = aeval T (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have key := hx (∑ k ∈ range (degree_2 T a + 1), aeval G (p.coeff k) * (C (N : ℤ) * l) ^ k) (by
      have n1 : T_structure (C (N : ℤ) * l) 1 ((2 ^ X) ^ 3) := ((T_structure.C (N : ℤ)).mul cp_log_q_times_H1_pi_le_q_times).mono le_rfl (by
        rw [pow_succ' _ 2, Int.cast_natCast, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast ex_mem_degree_sum.le) (by positivity))
      have two : (2 : ℝ) ≤ 2 ^ X := le_self_pow₀ one_le_two (by omega)
      refine (T_structure.G_sum _ (D := X * X * X + X) (B := (2 ^ X) ^ (4 * X) * (2 ^ X) ^ (X * X) * (2 ^ X) ^ (3 * X))
        fun k hk => ?_).mono (by nlinarith [Nat.le_self_pow three_ne_zero X]) ?_
      · have hk' : k ≤ X := (Nat.lt_succ_iff.1 (mem_range.1 hk)).trans hd
        have c1 : T_structure (p.coeff k) (X * X) ((2 ^ X) ^ (4 * X)) :=
          (primrec2_pair_fst X _ (one_le_pow₀ period_matrix_col0) ha k).mono (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hd)) (by
            rw [pow_mul]
            exact (pow_le_pow_left₀ (by positivity) (by rw [pow_succ' _ 3]; gcongr) _).trans
              (pow_le_pow_right₀ (one_le_pow₀ period_matrix_col0) hd))
        refine ((c1.comp period_matrix_col0 ideal_dimension_formula).mul ((n1.pow k).mono (D' := X) (by omega) ?_)).mono (le_of_eq (by ring)) le_rfl
        rw [pow_mul]; exact pow_le_pow_right₀ (one_le_pow₀ period_matrix_col0) hk'
      · have : ((range (degree_2 T a + 1)).card : ℝ) ≤ 2 ^ X := by
          rw [card_range]; exact_mod_cast (Nat.succ_le_succ hd).trans Nat.lt_two_pow_self
        refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
        rw [← pow_add, ← pow_add, ← pow_succ', ← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.mul_le_mul hX hX, Nat.mul_le_mul_left (X * X) hX]))
    (by
      rw [ev_field_point_unit, funext G2, sum_congr rfl fun k _ => by rw [← co], ← nd, ← Polynomial.eval_eq_sum_range, main_composite_result_height_bounds,
        Polynomial.eval_map_algebraMap, minpoly.aeval])
  rw [ev_field_point_unit] at key
  obtain ⟨a', a1, a2, a3⟩ := (h0 _ L T ex_mem_degree_sum.basis ℂ).2 φ (p.map (eval_ring_hom_transcendence_valuation_bounds_3 T)) (N * aeval x l) (p1.map _)
    (fun k => co k ▸ aeval_in_over_ring _ (mem_adjoin_of_mem_transcendence_valuation_bounds T) _) (by
      rw [nd, ← key]
      exact sum_congr rfl fun k _ => by rw [co, val_phi_aeval φ (mem_adjoin_of_mem_transcendence_valuation_bounds T), funext hφ])
  rw [main_composite_result_height_bounds, Polynomial.eval_map_algebraMap] at a2
  have : IsAlgClosure (kernel_sub T) L := ⟨inferInstance, inferInstance⟩
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic a) a2
  have perm_cond_apply : ∀ q : MvPolynomial (Fin m) ℤ, aeval (pt (g.toAlgHom.comp sup_intermediate_field.val)) q = val φ (g (aeval ξ q)) := fun q => by
    rw [ga, val_phi_aeval φ (val_in_ring_of_int g)]; rfl
  refine H1_pi_plus_terms_le_exp_T ⟨g.toAlgHom.comp sup_intermediate_field.val, by rw [perm_cond_apply, hf, map_zero, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]⟩ (mem_univ _) ?_
  rw [aeval_linear l1, one_mul, perm_cond_apply, sub_eq_zero]
  refine mul_left_cancel₀ height_bound_implications ?_
  rw [← a3, ← hg, ha_def, map_mul, map_natCast, valuation_val_mul φ (natCast_mem _ _) (by rw [ga]; exact aeval_in_over_ring _ (val_in_ring_of_int g) l)]
  simp

theorem main_result_algebraic_dependence_transfer_2 (sc : bounded_degree_extension_property_transcendence_valuation_bounds) (re : number_theoretic_transfer.vanishing_transfer_bounded_degree) (h0 : bottom_hereditary_and) (h3 : ideal_generation_bounds) : algebraic_dependence_transfer_algebraic_dependence_transfer_2 := fun κ ι _ S j R hR hκ hi h => by
  classical
  let e := Fintype.equivFin κ
  obtain ⟨c, c1, c2⟩ := re _ R hR hκ
  obtain ⟨C', C1, main_rank_bound⟩ := sc _ c (E 1 R) (hR.E 1) (T_lower_bound_via_x 1 hκ) c1
  have galois_root_adjoin : 2 ≤ R := le_trans (by norm_num) hR
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, -, torsion_bound_explicit, valuation_shifted_count, ex_mem_degree_sum⟩ := main_rank_bound ℂ (S ∘ e.symm) R galois_root_adjoin
  rw [E_add_cancel] at C1
  have hb : 9 * X ^ 3 ≤ E 5 R := hensel_derivative_val_one_factorization hR (Le.mono (j := 5) (Le.mul Le.le_of_le_default (Le.pow (Le.Le_antitone valuation_shifted_count
    (Le.pow (Le.le_of_le_R (E_geq_R_monotone_lower_bound 4 R)) (Le.le_of_le_R C1))) Le.le_of_le_default)))
  have fin_n_vector : ∀ {σ τ : Type} (k : σ → τ) (p : MvPolynomial σ ℤ) D B, T_structure p D B → T_structure (rename k p) D B :=
    fun k p D B hp t ρ h1 h2 => by rw [aeval_rename]; exact hp _ ρ h1 fun i => h2 _
  have theta_nonvanishing_bound : (N : L) ≠ 0 := Nat.cast_ne_zero.2 ex_mem_degree_sum.pos.ne'
  have val_in_ring_of_int : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => by
    have := mul_mem (mem_adjoin_of_ratCast T (N : ℚ)⁻¹) (ex_mem_degree_sum.hs i).val_in_ring_of_int
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ theta_nonvanishing_bound] at this
  have co : ∀ {σ : Type} (k : σ → Fin (Fintype.card κ)) (p : MvPolynomial σ ℤ),
      ((aeval (fun i => (⟨ξ (k i), val_in_ring_of_int _⟩ : integral_closure_with_rationals T)) p : integral_closure_with_rationals T) : L) = aeval (ξ ∘ k) p := fun k p =>
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (integral_closure_with_rationals T).subtype.comp (aeval (fun i => (⟨ξ (k i), val_in_ring_of_int _⟩ : integral_closure_with_rationals T)) : _ →ₐ[ℤ] integral_closure_with_rationals T).toRingHom)
      (g := (aeval (ξ ∘ k) : _ →ₐ[ℤ] L).toRingHom) (fun a => by simp) fun i => by simp) p
  have eval_composed_with_w_nonzero : ∀ p : MvPolynomial (Fin (Fintype.card κ)) ℤ, val ev (aeval ξ p) = aeval (S ∘ e.symm) p := fun p => by
    rw [val_phi_aeval ev val_in_ring_of_int, funext ex_mem_degree_sum.ev_eq_z]
  have up' : ∀ f : MvPolynomial κ ℤ, aeval S f = 0 → aeval ξ (rename e f) = 0 := fun f hf => by
    have := alg_indep_lift_zero ev (fun i => (⟨ξ (e i), val_in_ring_of_int _⟩ : integral_closure_with_rationals T)) j
      (by convert hi using 2 with i; rw [← val_apply_coe ev, ex_mem_degree_sum.ev_eq_z]; simp)
      (fun i => by
        obtain ⟨P, P0, poly_q, lie_adjoint_and_bilinear_forms⟩ := h i
        refine ⟨P, P0, Subtype.ext ((co (fun o : Option ι => e (o.elim i j)) P).trans ?_)⟩
        rw [← aeval_rename]
        refine c2 _ L _ X X _ T ξ ev N ex_mem_degree_sum (galois_root_adjoin.trans torsion_bound_explicit) le_rfl le_rfl _
          ((fin_n_vector _ _ _ _ poly_q).mono torsion_bound_explicit (pow_le_pow_right₀ one_le_two torsion_bound_explicit)) ?_
        rw [aeval_rename, ← lie_adjoint_and_bilinear_forms]
        exact congrArg (fun y => aeval y P) (funext fun o => by simp))
      f (by
        rw [← val_equals_phi ev, co e, ← aeval_rename, eval_composed_with_w_nonzero, aeval_rename, ← hf]
        exact congrArg (fun y => aeval y f) (funext fun o => by simp))
    rw [aeval_rename, ← co e, this]; rfl
  obtain ⟨𝓔, e1, e2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    {f : MvPolynomial κ ℤ | T_structure f (E 5 R) (2 ^ E 5 R) ∧ aeval S f = 0}).1
      (IsNoetherian.noetherian (R := MvPolynomial κ ℤ) _)
  refine ⟨𝓔, fun f hf => e1 hf, fun x hx f hf => ?_⟩
  have := step_indicator_diff_orthogonal_pair_lattice_steps h0 h3 ex_mem_degree_sum (galois_root_adjoin.trans torsion_bound_explicit) (x ∘ e.symm) (fun p p1 p2 => by
    rw [← aeval_rename]
    refine (Ideal.span_le (I := RingHom.ker (aeval x : _ →ₐ[ℤ] ℂ).toRingHom)).2 hx
      (show rename e.symm p ∈ Submodule.span _ _ from e2 ▸ Submodule.subset_span ⟨?_, ?_⟩)
    · exact (fin_n_vector _ _ _ _ p1).mono hb (pow_le_pow_right₀ one_le_two hb)
    · rw [aeval_rename, ← eval_composed_with_w_nonzero, p2, val_zero_eq_zero_cost_monotonicity_and_valuation_properties]) _ (up' f hf)
  rw [aeval_rename] at this
  exact Eq.trans (congrArg (fun y => aeval y f) (funext fun o => by simp)) this

end approximation_growth_bounds.Q
