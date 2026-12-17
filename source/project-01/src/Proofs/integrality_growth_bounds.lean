module
public import Proofs.derivative_height_bound
import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)

private theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_conditions e H)
    (hle : e ≤ e') : bounded_height_number_field_conditions e' H :=
  ⟨hH.1.trans hle, hH.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

private theorem height_rename_height_degree_bounds_2 {σ τ : Type} {e : ℕ} {H : MvPolynomial σ ℤ} (hH : bounded_height_number_field_conditions e H)
    (f : σ → τ) : bounded_height_number_field_conditions e (rename f H) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_aeval_eq_15, -⟩ := bounded_poly_closure_properties_holds σ τ e e H H
  exact h_aeval_eq_15 hH f

private theorem degree_bound_coeff_option {σ : Type} {e : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : bounded_height_number_field_conditions e R) (k : ℕ) : bounded_height_number_field_conditions e ((optionEquivLeft ℤ σ R).coeff k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_alg_independent_7, -⟩ := bounded_poly_closure_properties_holds σ σ e e 0 0
  exact (h_alg_independent_7 R hR).2 k

private theorem growth_bound_square {a : ℕ} {G G' : ℕ → ℕ} (hs : matrix_reduction_relation a G G') (g : ℕ) :
    G ((g + 1) ^ 2) ≤ G' g := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := hs
  have hle : ∀ b, b ≤ G b := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h_growth_axioms b
  have hsq : (g + 1) ^ 2 ≤ G g :=
    calc (g + 1) ^ 2 ≤ (a + g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        ((by omega : 2 ≤ a + 10).trans (Nat.le_self_pow two_ne_zero _))
      _ ≤ G g := h_growth_axioms g
  have tower_growth_result : ∀ i b, b ≤ G^[i] b := by
    intro i
    induction i with
    | zero => intro b; exact le_rfl
    | succ i ih => intro b; rw [Function.iterate_succ_apply]; exact (hle b).trans (ih _)
  calc G ((g + 1) ^ 2) ≤ G (G g) := hmono hsq
    _ = G^[2] g := rfl
    _ ≤ G^[7] (G^[2] g) := tower_growth_result 7 _
    _ = G^[9] g := (Function.iterate_add_apply G 7 2 g).symm
    _ ≤ G' g := is_match_at g

private theorem subst_empty_rename_eq_map {ι : Type} (q : MvPolynomial ι ℤ) :
    subst (Empty.elim : Empty → ℚ) (rename Sum.inr q) = map (algebraMap ℤ ℚ) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; simp [subst]
  | mul_X p i hp => rw [map_mul, map_mul, ← hp]; simp [subst]

private theorem aeval_subst_empty_elim_eq_aeval_sum_elim {τ K : Type} [Field K] [CharZero K] (z : τ → K)
    (f : MvPolynomial (Empty ⊕ τ) ℤ) :
    aeval z (subst (Empty.elim : Empty → ℚ) f) = aeval (Sum.elim Empty.elim z) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl e => exact e.elim
    | inr t => simp only [subst, map_mul] at hp ⊢; rw [hp]; simp

private theorem pderiv_rename_zero_when_target_not_in_image {σ τ : Type} {f : σ → τ} {l : τ} (hl : ∀ s, f s ≠ l)
    (p : MvPolynomial σ ℤ) : pderiv l (rename f p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (vars_rename f p h)
  exact hl s hs

private def option_elim_to_sum_inl_inr {n M : ℕ} (b : Fin (M + 1)) : Option (Fin n) → Fin n ⊕ Fin (M + 1) :=
  fun o => o.elim (Sum.inr b) Sum.inl

private theorem option_elim_to_sum_injective_number_field_approximation_and_witt_vectors {n M : ℕ} (b : Fin (M + 1)) :
    Function.Injective (option_elim_to_sum_inl_inr (n := n) b) := by
  rintro (_ | i) (_ | j) h <;> simp_all [option_elim_to_sum_inl_inr]

private def lift_polynomials_to_sum_type {n M : ℕ} (R : Fin (M + 1) → MvPolynomial (Option (Fin n)) ℤ) :
    Fin n ⊕ Fin (M + 1) → MvPolynomial (Empty ⊕ (Fin n ⊕ Fin (M + 1))) ℤ :=
  Sum.elim (fun _ => 0) fun b => rename Sum.inr (rename (option_elim_to_sum_inl_inr b) (R b))

private theorem eval_compose_option_elim_to_sum {K : Type} {n M : ℕ} (x : Fin (M + 1) → K) (T : Fin n → Fin (M + 1))
    (b : Fin (M + 1)) :
    Sum.elim (x ∘ T) x ∘ option_elim_to_sum_inl_inr b = fun o : Option (Fin n) => o.elim (x b) (x ∘ T) := by
  funext o
  cases o <;> rfl

private theorem elimination_step_with_nonvanishing_derivative {K : Type} [Field K] [CharZero K] {n M : ℕ} (x : Fin (M + 1) → K)
    (T : Fin n → Fin (M + 1)) (R : Fin (M + 1) → MvPolynomial (Option (Fin n)) ℤ)
    (r_nonneg : ∀ b, aeval (fun o : Option (Fin n) => o.elim (x b) (x ∘ T)) (R b) = 0)
    (hR1 : ∀ b, aeval (fun o : Option (Fin n) => o.elim (x b) (x ∘ T)) (pderiv none (R b)) ≠ 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map Function.Embedding.inl)
      (fun i => subst (Empty.elim : Empty → ℚ) (lift_polynomials_to_sum_type R i)) (Sum.elim (x ∘ T) x) := by
  have opaque_X_property_from_group_data : ∀ j : Fin n, (Sum.inl j : Fin n ⊕ Fin (M + 1)) ∈
      Finset.univ.map Function.Embedding.inl :=
    fun j => Finset.mem_map_of_mem _ (Finset.mem_univ j)
  have hout : ∀ b : Fin (M + 1), (Sum.inr b : Fin n ⊕ Fin (M + 1)) ∉
      Finset.univ.map Function.Embedding.inl := by
    intro b hb
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hb
    simp at hj
  refine ⟨fun i hi => ?_, fun v ratio_le_sum_cross hsum => ?_⟩
  · cases i with
    | inl j => exact absurd (opaque_X_property_from_group_data j) hi
    | inr b =>
      simp only [lift_polynomials_to_sum_type, Sum.elim_inr, subst_empty_rename_eq_map, aeval_map_algebraMap, aeval_rename,
        eval_compose_option_elim_to_sum]
      exact r_nonneg b
  · funext l
    cases l with
    | inl j => exact ratio_le_sum_cross _ (opaque_X_property_from_group_data j)
    | inr b =>
      have hb := hsum (Sum.inr b) (hout b)
      simp only [lift_polynomials_to_sum_type, Sum.elim_inr, subst_empty_rename_eq_map, pderiv_map, aeval_map_algebraMap] at hb
      rw [Finset.sum_eq_single (Sum.inr b)] at hb
      · have e : pderiv (Sum.inr b) (rename (option_elim_to_sum_inl_inr b) (R b)) =
            rename (option_elim_to_sum_inl_inr b) (pderiv none (R b)) :=
          pderiv_rename (option_elim_to_sum_injective_number_field_approximation_and_witt_vectors b) none (R b)
        rw [e, aeval_rename, eval_compose_option_elim_to_sum] at hb
        exact (mul_eq_zero.mp hb).resolve_right (hR1 b)
      · intro l _ hl
        cases l with
        | inl j => rw [ratio_le_sum_cross _ (opaque_X_property_from_group_data j), zero_mul]
        | inr c =>
          rw [pderiv_rename_zero_when_target_not_in_image, map_zero, mul_zero]
          rintro (_ | i) h
          · exact hl (by simp_all [option_elim_to_sum_inl_inr])
          · simp [option_elim_to_sum_inl_inr] at h
      · intro h
        exact absurd (Finset.mem_univ _) h

private theorem option_eval2_eq_aeval {σ S : Type} [CommRing S] (s : S) (t : σ → S)
    (R : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom s =
      aeval (fun o : Option σ => o.elim s t) R := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases i with
    | none => rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    | some j =>
      rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      rfl

private theorem field_extension_elimination {K F : Type} [Field K] [Field F] {n M e : ℕ}
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (T : Fin n → Fin (M + 1))
    (h : MvPolynomial (Fin (M + 1)) ℤ) (R : MvPolynomial (Option (Fin n)) ℤ) (hR : R ≠ 0)
    (r_expression : bounded_height_number_field_conditions e R) (hrel : aeval (fun o : Option (Fin n) => o.elim (aeval x h) (x ∘ T)) R = 0)
    (hhx : aeval x h ≠ 0) (hy : zero_preserving_map x y) (hhy : aeval y h = 0) :
    has_small_degree_annihilator e (y ∘ T) := by
  set Q := optionEquivLeft ℤ (Fin n) R with hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := fun h0 =>
    hR ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  set k := Q.natTrailingDegree with hk
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc : Q.coeff k = Q'.coeff 0 := by
    have := Polynomial.coeff_mul_X_pow Q' k 0
    rwa [zero_add, mul_comm, ← hQ'] at this
  have h_alg_indep_apply : Q.coeff k ≠ 0 := Polynomial.trailingCoeff_eq_zero.not.mpr h_log_height_nonneg_2
  have h_second_component_25 : bounded_height_number_field_conditions e (Q.coeff k) := degree_bound_coeff_option r_expression k
  have hx : Q'.eval₂ (aeval (x ∘ T)).toRingHom (aeval x h) = 0 := by
    have e₁ := option_eval2_eq_aeval (aeval x h) (x ∘ T) R
    rw [hrel, ← hQ, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at e₁
    exact (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero _ hhx)
  have hf : ∀ {S : Type} [CommRing S] (w : Fin (M + 1) → S),
      aeval w (Q'.eval₂ (rename T).toRingHom h) =
        Q'.eval₂ (aeval (w ∘ T)).toRingHom (aeval w h) := by
    intro S _ w
    have e₂ := Polynomial.hom_eval₂ Q' (rename T).toRingHom (aeval w).toRingHom h
    have e₃ : (aeval w).toRingHom.comp (rename T).toRingHom = (aeval (w ∘ T)).toRingHom :=
      RingHom.ext fun (q : MvPolynomial (Fin n) ℤ) => by simp [aeval_rename]
    rw [e₃] at e₂
    exact e₂
  have hyf := hy _ ((hf x).trans hx)
  rw [hf y, hhy, Polynomial.eval₂_at_zero] at hyf
  exact ⟨Q.coeff k, h_alg_indep_apply, h_second_component_25, by rw [hc]; exact hyf⟩

private def extract_inl_index {n m : ℕ}
    (t : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m))) : Fin n :=
  (Finset.mem_map.mp t.2).choose

private theorem extract_inl_index_roundtrip {n m : ℕ}
    (t : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m))) :
    Sum.inl (extract_inl_index t) = t.1 :=
  (Finset.mem_map.mp t.2).choose_spec.2

private theorem iterated_elimination_bound {a : ℕ} {G : ℕ → ℕ} (h_nondeg_jacobian_lift : nondeg_jacobian_and_lift G)
    (het : jacobian_determinant_valuation_bounds a G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (ha : P.M + 1 ≤ a) (theta_in_nonunits : pair_good_condition g P T) {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : zero_preserving_map P.x y) {h : MvPolynomial (Fin (P.M + 1)) ℤ} (hh : bounded_height_number_field_conditions g h)
    (hhx : aeval P.x h ≠ 0) (hhy : aeval y h = 0) : has_small_degree_annihilator (G ((g + 1) ^ 2)) (y ∘ T) := by
  choose R hRb r_nonneg hR1 using (h_nondeg_jacobian_lift g P T theta_in_nonunits).1
  have hT : Function.Injective T := theta_in_nonunits.2.1.injective.of_comp
  have hcard : Fintype.card (Fin P.n ⊕ Fin (P.M + 1)) ≤ 2 * a := by
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
    omega
  have hg : g ≤ (g + 1) ^ 2 := by nlinarith
  have hρ : ∀ i, bounded_height_number_field_conditions ((g + 1) ^ 2) (lift_polynomials_to_sum_type R i) := by
    rintro (j | b)
    · obtain ⟨-, house_zero_eq_zero_house_function_and_theta_polynomials, -⟩ := bounded_poly_closure_properties_holds (Empty ⊕ (Fin P.n ⊕ Fin (P.M + 1))) Empty
        ((g + 1) ^ 2) 0 0 0
      exact house_zero_eq_zero_house_function_and_theta_polynomials
    · exact height_rename_height_degree_bounds_2 (height_rename_height_degree_bounds_2 (hRb b) _) _
  have hh' : bounded_height_number_field_conditions ((g + 1) ^ 2)
      (rename Sum.inr (rename Sum.inr h) : MvPolynomial (Empty ⊕ (Fin P.n ⊕ Fin (P.M + 1))) ℤ) :=
    height_rename_height_degree_bounds_2 (height_rename_height_degree_bounds_2 (poly_degree_monotone_algebraic_independence_bounding hh hg) _) _
  obtain ⟨Q, hQb, h_log_height_nonneg_2, not_in_vanishing_ideal_2⟩ := het ((g + 1) ^ 2) ℚ P.K Empty (Fin P.n ⊕ Fin (P.M + 1))
    Empty.elim (Finset.univ.map Function.Embedding.inl) (lift_polynomials_to_sum_type R)
    (rename Sum.inr (rename Sum.inr h)) (Sum.elim (P.x ∘ T) P.x) hcard hρ hh'
    (elimination_step_with_nonvanishing_derivative P.x T R r_nonneg hR1)
  have hx' : aeval (Sum.elim (P.x ∘ T) P.x)
      (subst (Empty.elim : Empty → ℚ) (rename Sum.inr (rename Sum.inr h))) = aeval P.x h := by
    rw [subst_empty_rename_eq_map, aeval_map_algebraMap, aeval_rename]
    rfl
  rw [hx', aeval_subst_empty_elim_eq_aeval_sum_elim] at not_in_vanishing_ideal_2
  let e : Empty ⊕ Option (Finset.univ.map (Function.Embedding.inl :
      Fin P.n ↪ Fin P.n ⊕ Fin (P.M + 1))) → Option (Fin P.n) :=
    Sum.elim Empty.elim (Option.map extract_inl_index)
  have he : Function.Injective e := by
    rintro (u | _ | t) (u' | _ | t') heq
    · exact u.elim
    · exact u.elim
    · exact u.elim
    · exact u'.elim
    · rfl
    · simp [e] at heq
    · exact u'.elim
    · simp [e] at heq
    · simp only [e, Sum.elim_inr, Option.map_some, Option.some.injEq] at heq
      congr 2
      apply Subtype.ext
      rw [← extract_inl_index_roundtrip t, ← extract_inl_index_roundtrip t', heq]
  have hR : rename e Q ≠ 0 := fun h0 => h_log_height_nonneg_2 (by
    rw [(rename_injective e he) (h0.trans (map_zero _).symm)]
    simp [subst])
  refine field_extension_elimination P.x y T h (rename e Q) hR (height_rename_height_degree_bounds_2 hQb e) ?_ hhx hy hhy
  have hcomp : (fun o : Option (Fin P.n) => o.elim (aeval P.x h) (P.x ∘ T)) ∘ e =
      Sum.elim Empty.elim fun o => o.elim (aeval P.x h) fun t => Sum.elim (P.x ∘ T) P.x t.1 := by
    funext s
    rcases s with u | _ | t
    · exact u.elim
    · rfl
    · change P.x (T (extract_inl_index t)) = Sum.elim (P.x ∘ T) P.x t.1
      rw [← extract_inl_index_roundtrip t]
      rfl
  rw [aeval_rename, hcomp]
  exact not_in_vanishing_ideal_2

private theorem bounded_point_existence {K F ι : Type} [Field K] [Field F] (w : ι → K) (w' : ι → F)
    (hrel : zero_preserving_map w w') (S : Set K)
    (hS : ∀ x ∈ S, ∃ a b : MvPolynomial ι ℤ, aeval w' b ≠ 0 ∧ aeval w b * x = aeval w a) :
    ∃ z : pointed_stalk_hom K F, (∀ x ∈ S, x ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l := by
  let M₀ : Submonoid (MvPolynomial ι ℤ) :=
    { carrier := {p | aeval w' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have h_continuous_bound : ∀ s : M₀, aeval w' (s : MvPolynomial ι ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w).toRingHom) fun s => Ne.isUnit fun h => h_continuous_bound s (hrel _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w').toRingHom) fun s => Ne.isUnit (h_continuous_bound s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w' p :=
    fun p => IsLocalization.lift_eq _ _
  have existence_of_differentiable_determinant_function : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hrel p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (h_continuous_bound s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' existence_of_differentiable_determinant_function).comp
      (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have complex_sign_to_zmod2 : ∀ x, (pointed_stalk_hom.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold pointed_stalk_hom.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ =
          Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨pointed_stalk_hom.mk ψ.range φ, fun x hx => ?_, fun l => ⟨?_, ?_⟩⟩
  · change x ∈ ψ.range
    obtain ⟨a, b, hb, hab⟩ := hS x hx
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) a (⟨b, hb⟩ : M₀))
    rw [map_mul, hψ, hψ, mul_comm] at e
    have hbw : aeval w b ≠ 0 := fun h => hb (hrel _ h)
    exact RingHom.mem_range.mpr ⟨_, mul_left_cancel₀ hbw (e.trans hab.symm)⟩
  · change w l ∈ ψ.range
    exact RingHom.mem_range.mpr ⟨algebraMap _ _ (X l), by rw [hψ, aeval_X]⟩
  · have e := complex_sign_to_zmod2 (algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

theorem main_result_instance_number_field_approximation_and_witt_vectors_3 : transfer_number_field_approximation_and_witt_vectors_3 := by
  intro a G G' reduce_polynomial_identity_to_S h_nondeg_jacobian_lift het g P T ha theta_in_nonunits F _ y hy
  by_cases hex : ∃ h : MvPolynomial (Fin (P.M + 1)) ℤ, bounded_height_number_field_conditions g h ∧ aeval P.x h ≠ 0 ∧ aeval y h = 0
  · obtain ⟨h, hh, hhx, hhy⟩ := hex
    obtain ⟨H, h_alg_indep_apply, h_second_component_25, h_elimination_bound⟩ := iterated_elimination_bound h_nondeg_jacobian_lift het ha theta_in_nonunits hy hh hhx hhy
    exact Or.inl ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding h_second_component_25 (growth_bound_square reduce_polynomial_identity_to_S g), h_elimination_bound⟩
  · simp only [not_exists, not_and] at hex
    obtain ⟨z, h_witness_7, hzx⟩ := bounded_point_existence P.x y hy {f | bounded_rational_expression g P.x f}
      fun f ⟨a', b', _, hb', hbx, hab⟩ => ⟨a', b', hex b' hb' hbx, hab⟩
    exact Or.inr ⟨z, fun f hf => h_witness_7 f hf, hzx⟩

end bounded_height_framework_2.V.four_distinct_indices
