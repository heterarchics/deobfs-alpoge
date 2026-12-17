import Proofs.adic_completion_expansion

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Filter PowerSeries Matrix Nat
variable {R S A n : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ}

structure divisibility_data (p : ℕ) (A : Type) [CommRing A] : Prop where
  list_to_fin_function : ∀ k : ℕ, k ≠ 0 → IsRegular (k : A)
  p0 : p ≠ 0
  q : ∀ j, ∃ q : A, (j + 1)! • q = (p : A) ^ j
variable (p) in
def monotone_predicate_le (k a : ℕ) (f : A⟦X⟧) : Prop := ∀ j ≤ k, (p : A) ^ j ∣ p ^ a * coeff j f
theorem monotone_predicate_le.mul {k a b : ℕ} {f g : A⟦X⟧} (h : monotone_predicate_le p k a f) (h' : monotone_predicate_le p k b g) : monotone_predicate_le p k (a + b) (f * g) := fun j l => by
  rw [coeff_mul, Finset.mul_sum]
  refine Finset.dvd_sum fun c e => ?_
  replace e : c.1 + c.2 = j := by simpa using e
  rw [← e, pow_add, pow_add, mul_mul_mul_comm]
  exact mul_dvd_mul (h _ (by omega)) (h' _ (by omega))
theorem monotone_predicate_le.factorial_power_bound_inductive_growth_and_conjugacy_bounds {k a b : ℕ} {M N : Matrix n n A⟦X⟧} (h : ∀ i j, monotone_predicate_le p k a (M i j)) (h' : ∀ i j, monotone_predicate_le p k b (N i j)) (i j : n) :
    monotone_predicate_le p k (a + b) ((M * N) i j) := fun c l => by
  rw [mul_apply, map_sum, Finset.mul_sum]; exact Finset.dvd_sum fun r _ => (h i r).mul (h' r j) c l
abbrev lifting_data_pade_approximation_main (p : ℕ) : Subring A⟦X⟧ := (rescale (p : A)).range
theorem mem_p_divisible_subring_iff {f : A⟦X⟧} : f ∈ lifting_data_pade_approximation_main p ↔ ∀ j, (p : A) ^ j ∣ coeff j f := ⟨fun ⟨g, e⟩ j => ⟨_, e ▸ coeff_rescale g _ j⟩, fun h => by
  choose g e using h
  exact ⟨mk g, PowerSeries.ext fun j => by rw [coeff_rescale, coeff_mk, e]⟩⟩
theorem monotone_predicate_le.of_exists_and_bound {f : A⟦X⟧} (h : f ∈ lifting_data_pade_approximation_main p) (k : ℕ) : monotone_predicate_le p k 0 f := fun j _ => (mem_p_divisible_subring_iff.1 h j).mul_left _
theorem rescale_C_eq_C (c a : A) : rescale c (C a) = C a := PowerSeries.ext fun j => by cases j <;> simp [coeff_rescale, coeff_C]
theorem C_mem_p_divisible_subring (a : A) : C a ∈ lifting_data_pade_approximation_main p := ⟨_, rescale_C_eq_C _ a⟩
theorem C_comp_mem_p_divisible_subring (x : R →+* A) (f : R) : C.comp x f ∈ lifting_data_pade_approximation_main p := C_mem_p_divisible_subring _
omit [Fintype n] [DecidableEq n] in
theorem monotone_predicate_le.map {x : R →+* A⟦X⟧} (h : ∀ f, x f ∈ lifting_data_pade_approximation_main p) (M : Matrix n n R) (k : ℕ) (i j : n) : monotone_predicate_le p k 0 (M.map x i j) := .of_exists_and_bound (h _) k
namespace divisibility_data
variable (T : divisibility_data p A)
def closure_transfer_across_spans : polynomial_function_family A⟦X⟧ where
  J := (Ideal.span {X} ^ ·)
  haus _ := eq_zero_of_mem_all_powers
  exists_compl_x _ _ := cauchySeq_hasSum_of_precomplete
  list_to_fin_function k a h := PowerSeries.ext fun j => (T.list_to_fin_function _ k.succ_ne_zero).2 (by
    beta_reduce
    rw [← coeff_mul_C, map_natCast, cast_succ, h, map_zero, zero_mul])
  π := C (p : A) * X
  reg a h := PowerSeries.ext fun j => (T.list_to_fin_function _ T.p0).1 (by
    simpa only [mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_zero, mul_zero] using congrArg (coeff (j + 1)) h)
  q j := C (T.q j).choose * X ^ j
  hq j := by rw [← smul_mul_assoc, ← map_nsmul, (T.q j).choose_spec, map_pow, mul_pow]
  rational_theta_series k := cofinite_eq_atTop ▸ (eventually_ge_atTop k).mono fun j l =>
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right l (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) j))
theorem definable_x (T' : divisibility_data p S) (f : A →+* S) : T.closure_transfer_across_spans.compatible_subring_structure T'.closure_transfer_across_spans (polynomial_function_family.to_onnf_abbrev (PowerSeries.map f)) := polynomial_function_family.relation_lifts_to_graph _ (fun k z => by
  simp only [closure_transfer_across_spans, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact fun h => by simpa using map_dvd (PowerSeries.map f) h) (by simp [closure_transfer_across_spans])
include T in
theorem dvd_map {a b c k : ℕ} {z : A} (h : (p : A) ^ k ∣ p ^ a * z) (l : a + c ≤ b + k) : (p : A) ^ c ∣ p ^ b * z := by
  obtain ⟨w, e⟩ := h
  exact ⟨p ^ (b + k - (a + c)) * w, ((T.list_to_fin_function _ T.p0).pow a).1 (by
    beta_reduce
    rw [mul_left_comm, e, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← pow_add, add_tsub_cancel_of_le l])⟩
variable {u : Fin m → A⟦X⟧} {a : (Fin m → ℕ) → A⟦X⟧}
theorem coe (j : ℕ) : ∀ᶠ s in atTop, coeff j (T.closure_transfer_across_spans.S u a) = ∑ I ∈ s, coeff j (T.closure_transfer_across_spans.co I * (polynomial_function_family.monomial_to_poly u I * a I)) :=
  (T.closure_transfer_across_spans.bounded_sum_inductive u a (j + 1)).mono fun s h => by
    rw [← map_sum, ← sub_eq_zero, ← map_sub]
    exact X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.span_singleton_pow (X : A⟦X⟧) _ ▸ h)) j j.lt_succ_self
theorem term (I : Fin m → ℕ) (z : A⟦X⟧) :
    T.closure_transfer_across_spans.co I * (polynomial_function_family.monomial_to_poly u I * (∏ i, (I i)!) • z) = polynomial_function_family.monomial_to_poly (fun i => T.closure_transfer_across_spans.π * u i) I * z := by
  rw [mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, polynomial_function_family.co_intertwining, ← Finset.prod_pow_eq_pow_sum, ← mul_assoc, polynomial_function_family.monomial_to_poly, polynomial_function_family.monomial_to_poly,
    ← Finset.prod_mul_distrib]
  simp only [mul_pow]
theorem grow_function {k b g : ℕ} (hu : ∀ i, T.closure_transfer_across_spans.π * u i ∈ lifting_data_pade_approximation_main p ∧ (p : A⟦X⟧) ^ g ∣ T.closure_transfer_across_spans.π * u i) (h : ∀ I, ∑ i, I i ≤ k →
    ∃ Q ∈ lifting_data_pade_approximation_main p, p ^ (b + (g * ∑ i, I i - k)) • a I = (∏ i, (I i)!) • Q) : monotone_predicate_le p k b (T.closure_transfer_across_spans.S u a) := fun j l => by
  obtain ⟨s, e⟩ := (T.coe (u := u) (a := a) j).exists
  rw [e, Finset.mul_sum]
  refine Finset.dvd_sum fun I _ => ?_
  have d : ∀ r, (∀ i, r ∣ T.closure_transfer_across_spans.π * u i) → r ^ ∑ i, I i ∣ polynomial_function_family.monomial_to_poly (fun i => T.closure_transfer_across_spans.π * u i) I := fun r t => by
    rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (t i) _
  by_cases c : ∑ i, I i ≤ j
  · obtain ⟨Q, q_bracket_bound, pm_identity⟩ := h I (c.trans l)
    have := congrArg (coeff j) (T.term (u := u) I Q)
    rw [← pm_identity, mul_smul_comm, mul_smul_comm, map_nsmul, nsmul_eq_mul, cast_pow] at this
    by_cases o : g * ∑ i, I i ≤ j
    · exact T.dvd_map (this ▸ mem_p_divisible_subring_iff.1 (mul_mem (prod_mem fun i _ => pow_mem (hu i).1 _) q_bracket_bound) j) (by omega)
    · obtain ⟨w, t⟩ := (d _ fun i => (hu i).2).mul_right Q
      rw [t, ← pow_mul, ← map_natCast (C (R := A)), ← map_pow, coeff_C_mul] at this
      exact T.dvd_map ⟨_, this⟩ (by omega)
  · have := congrArg (coeff j) (T.term (u := u) I (a I))
    rw [X_pow_dvd_iff.1 ((d X fun i => (dvd_mul_left _ _).mul_right _).mul_right _) j (by omega), mul_smul_comm,
      mul_smul_comm, map_nsmul, nsmul_eq_mul] at this
    rw [(T.list_to_fin_function _ (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero _)).1 (this.trans (mul_zero _).symm), mul_zero]
    exact dvd_zero _
variable (c : differential_matrix_data R n m) {t : Fin m → R} (e : frame_structure_pade_approximation_main p t) (dt : ∀ i j, c.d i (t j) = if i = j then 1 else 0)
include e dt
theorem comp_coeff_in_ideal (x : R →+* A) (hu : ∀ i, u i ∈ lifting_data_pade_approximation_main p) (f : R) : c.transfer_relation_c T.closure_transfer_across_spans (C.comp x) u f ∈ lifting_data_pade_approximation_main p := mem_p_divisible_subring_iff.2 fun j => by
  choose w hw using hu
  let N : Ideal A⟦X⟧ := .span {(p : A⟦X⟧) ^ j, X ^ (j + 1)}
  let I : Ideal (A⟦X⟧ ⧸ N) := .span {(p : A⟦X⟧ ⧸ N), Ideal.Quotient.mk N X}
  have := nilpotent_ideal_is_adic_complete_adic_completion_fundamentals (I := I) ((Ideal.FG.isNilpotent_iff_le_nilradical (Submodule.fg_span (by simp))).2 (Ideal.span_le.2
    (Set.pair_subset (mem_nilradical.2 ⟨j, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inl rfl))⟩)
      (mem_nilradical.2 ⟨j + 1, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr rfl))⟩))))
  have project_onto_lie_g : (p : A⟦X⟧ ⧸ N) ∈ I := Ideal.subset_span (.inl rfl)
  have linear_independence_degree_bound_pair_type : ∀ z, Ideal.Quotient.mk N (X * z) ∈ I := fun z => map_mul (Ideal.Quotient.mk N) X z ▸
    I.mul_mem_right _ (Ideal.subset_span (.inr rfl))
  obtain ⟨τ, ⟨t1, t2⟩, -⟩ := e _ I this project_onto_lie_g ((Ideal.Quotient.mk N).comp (C.comp x))
    (fun i => Ideal.Quotient.mk N (C (x (t i)) + X * w i)) fun i => by simpa using linear_independence_degree_bound_pair_type _
  let ρ := Ideal.quotientMap (I := N) N (rescale (p : A)) (Ideal.span_le.2 (Set.pair_subset
    (Ideal.subset_span (.inl (by simp))) (Ideal.mem_span_pair.2 ⟨0, C (p : A) ^ (j + 1), by simp [mul_pow]⟩)))
  have r : ∀ z, ρ (Ideal.Quotient.mk N z) = Ideal.Quotient.mk N (rescale (p : A) z) := fun _ => rfl
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (τ f)
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq.1 ((DFunLike.congr_fun (e.ext project_onto_lie_g
    (x' := (Ideal.Quotient.mk N).comp (c.transfer_relation_c T.closure_transfer_across_spans (C.comp x) u)) (x := ρ.comp τ) (fun f => by
      obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 (t1 f)
      obtain ⟨y, k⟩ := (c.pi_divides_Y_and T.closure_transfer_across_spans (C.comp x) u).1 f
      rw [RingHom.comp_apply, RingHom.comp_apply, eq_add_of_sub_eq k, eq_add_of_sub_eq h.symm]
      simp only [RingHom.comp_apply, map_add, map_mul, r, rescale_C_eq_C, rescale_X, add_sub_add_right_eq_sub, map_natCast, closure_transfer_across_spans,
        mul_assoc]
      exact sub_mem (I.mul_mem_right _ project_onto_lie_g) (add_mem (I.mul_mem_left _ project_onto_lie_g) (I.mul_mem_left _ (I.mul_mem_right _ project_onto_lie_g))))
    fun i => by simp only [RingHom.comp_apply, t2, r, c.dual_basis_action _ _ _ dt, map_add (rescale _), map_mul (rescale _), rescale_C_eq_C,
      rescale_X, hw]; rfl) f).trans ((congrArg ρ hz.symm).trans (r z))))
  rw [eq_add_of_sub_eq h.symm, map_add, map_add, coeff_rescale, ← map_natCast (C (R := A)), ← map_pow, coeff_mul_C,
    X_pow_dvd_iff.1 (dvd_mul_left (X ^ (j + 1)) b) j j.lt_succ_self, add_zero]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)
theorem main_conclusion_under_induction (x : R →+* A) (hu : ∀ i, u i ∈ lifting_data_pade_approximation_main p) {ψ : R →+* R} (l : ∀ f, (p : R) ∣ ψ f - f ^ p) : ∃ v : Fin m → A⟦X⟧, ∀ k,
    c.transfer_relation_c T.closure_transfer_across_spans (C.comp x) u (ψ (t k)) = C.comp x (ψ (t k)) + T.closure_transfer_across_spans.π * v k ∧ T.closure_transfer_across_spans.π * v k ∈ lifting_data_pade_approximation_main p ∧ (p : A⟦X⟧) ^ 2 ∣ T.closure_transfer_across_spans.π * v k := by
  have d := fun f => Dvd.dvd.trans (a := (p : A⟦X⟧)) ⟨X, by simp [closure_transfer_across_spans]⟩ ((c.pi_divides_Y_and T.closure_transfer_across_spans (C.comp x) u).1 f)
  choose v boolean_component_weight using fun k => (c.pi_divides_Y_and T.closure_transfer_across_spans (C.comp x) u).1 (ψ (t k))
  refine ⟨v, fun k => ⟨eq_add_of_sub_eq' (boolean_component_weight k), boolean_component_weight k ▸ sub_mem (T.comp_coeff_in_ideal c e dt x hu _) (C_mem_p_divisible_subring _), boolean_component_weight k ▸ ?_⟩⟩
  obtain ⟨g, h⟩ := l (t k)
  rw [eq_add_of_sub_eq h, map_add, map_add, map_mul, map_mul, map_natCast, map_natCast, add_sub_add_comm, ← mul_sub, map_pow,
    map_pow]
  exact dvd_add (sq (p : A⟦X⟧) ▸ mul_dvd_mul_left _ (d g)) (by simpa using dvd_sub_pow_of_dvd_sub (d (t k)) 1)
end divisibility_data
variable (p) in
def differential_matrix_data.abs_val_le_pow (c : differential_matrix_data R n m) (k a : ℕ) : Prop := ∀ I, ∑ i, I i = k → ∀ i j, ∃ Q, p ^ a • c.cons_vector (product_eval I) i j = (∏ i, (I i)!) • Q
theorem differential_matrix_data.abs_val_le_pow.mono {c : differential_matrix_data R n m} {k a b : ℕ} (h : c.abs_val_le_pow p k a) (l : a ≤ b) : c.abs_val_le_pow p k b := fun I e i j => (h I e i j).elim
  fun Q t => ⟨p ^ (b - a) • Q, by rw [smul_comm, ← t, smul_smul, ← pow_add, tsub_add_cancel_of_le l]⟩
theorem divisibility_data.matrix_Y_divisibility (T : divisibility_data p A) (c : differential_matrix_data R n m) {u : Fin m → A⟦X⟧} {x : R →+* A⟦X⟧} {k b g : ℕ} (hx : ∀ f, x f ∈ lifting_data_pade_approximation_main p)
    (hu : ∀ i, T.closure_transfer_across_spans.π * u i ∈ lifting_data_pade_approximation_main p ∧ (p : A⟦X⟧) ^ g ∣ T.closure_transfer_across_spans.π * u i) (h : ∀ l ≤ k, c.abs_val_le_pow p l (b + (g * l - k))) (i j : n) :
    monotone_predicate_le p k b (c.Y T.closure_transfer_across_spans x u i j) := c.Y_apply T.closure_transfer_across_spans x u i j ▸ T.grow_function hu fun I l => (h _ l I rfl i j).elim fun Q t =>
  ⟨x Q, hx Q, by rw [← map_nsmul, t, map_nsmul]⟩
theorem divisibility_data.co (T : divisibility_data p R) (I : Fin m → ℕ) : ∃ q : R, (∏ i, (I i)!) • q = (p : R) ^ ∑ i, I i := by
  choose q s using fun j => show ∃ q : R, j ! • q = (p : R) ^ j by
    cases j with
    | zero => simp
    | succ j => exact (T.q j).elim fun q s => ⟨p * q, by rw [← mul_smul_comm, s, _root_.pow_succ']⟩
  exact ⟨_, by rw [← Finset.prod_smul _ _ fun i => q (I i), ← Finset.prod_pow_eq_pow_sum]; simp only [s]⟩
theorem divisibility_data.map_submodule_by_linear (T : divisibility_data p R) : divisibility_data p (MvPolynomial (Fin m) R) := ⟨fun k z => (Commute.isRegular_iff (.all _)).2 fun a b s =>
    MvPolynomial.ext _ _ fun I => (T.list_to_fin_function k z).1 (by
      simpa only [← map_natCast MvPolynomial.C, MvPolynomial.coeff_C_mul] using congrArg (·.coeff I) s),
  T.p0, fun j => (T.q j).elim fun q s => ⟨.C q, by rw [← map_nsmul, s, map_pow, map_natCast]⟩⟩
theorem divisibility_data.mv_coeff_divisibility (T : divisibility_data p R) {a : (Fin m → ℕ) → R} {b : ℕ} (I : Fin m → ℕ) (h : (p : MvPolynomial (Fin m) R) ^ ∑ i, I i ∣
    p ^ b • coeff (∑ i, I i) (T.map_submodule_by_linear.closure_transfer_across_spans.S (fun i => C (.X i)) fun I => C.comp MvPolynomial.C (a I))) :
    ∃ Q, p ^ b • a I = (∏ i, (I i)!) • Q := by
  choose co hc using T.co (m := m)
  obtain ⟨w, hw⟩ := h
  obtain ⟨z, integer_matrix_one, total_scale⟩ := ((T.map_submodule_by_linear.coe (u := fun i => C (.X i)) (a := fun I => C.comp MvPolynomial.C (a I))
    (∑ i, I i)).and (eventually_ge_atTop {I})).exists
  have k : ∀ K, T.map_submodule_by_linear.closure_transfer_across_spans.co K * (polynomial_function_family.monomial_to_poly (fun i => C (.X i)) K * C.comp MvPolynomial.C (a K)) =
      C (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm K) (co K * a K)) * X ^ ∑ i, K i := fun K => by
    rw [T.map_submodule_by_linear.closure_transfer_across_spans.eq_of_forall_mul_equiv (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero _) ((T.map_submodule_by_linear.closure_transfer_across_spans.co_intertwining K).trans
      (show _ = _ • (C (MvPolynomial.C (co K)) * X ^ ∑ i, K i) by
        rw [← smul_mul_assoc, ← map_nsmul, ← map_nsmul, hc]; simp [divisibility_data.closure_transfer_across_spans, mul_pow]))]
    simp [MvPolynomial.monomial_eq, polynomial_function_family.monomial_to_poly, Finsupp.prod_fintype]
    ring
  rw [integer_matrix_one, ← cast_pow, ← nsmul_eq_mul] at hw
  replace hw := congrArg (·.coeff (Finsupp.equivFunOnFinite.symm I)) hw
  beta_reduce at hw
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem I
    (total_scale (Finset.mem_singleton_self I)) fun K _ o => by
      rw [k, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp [o], k, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
    MvPolynomial.coeff_monomial, if_pos rfl] at hw
  exact ⟨_, ((T.list_to_fin_function _ T.p0).pow (∑ i, I i)).1 (by
    beta_reduce
    rw [mul_smul_comm (∏ i, _), ← cast_pow p (∑ i, I i), ← nsmul_eq_mul _ (w.coeff _), ← hw, cast_pow, ← hc,
      smul_mul_assoc, mul_smul_comm])⟩
theorem max_distance (T : divisibility_data p R) (c : differential_matrix_data R n m) {t : Fin m → R} (e : frame_structure_pade_approximation_main p t) (dt : ∀ i j, c.d i (t j) = if i = j then 1 else 0)
    {ψ : R →+* R} (l : ∀ f, (p : R) ∣ ψ f - f ^ p) (h : ∀ i f, c.d i (ψ f) = ∑ k, c.d i (ψ (t k)) * ψ (c.d k f))
    {G G' : Matrix n n R} (fl : ∀ i, G.map (c.d i) + G * c.B i = (∑ k, c.d i (ψ (t k)) • (c.B k).map ψ) * G)
    (g : G' * G = p ^ 2 • 1) (E : ℕ) (mu_prime_at_base : 0 < E) (k : ℕ) : c.abs_val_le_pow p k (8 * E + k / E) := by
  have step : ∀ k a, (∀ l ≤ k, c.abs_val_le_pow p l (a + (2 * l - k))) → c.abs_val_le_pow p k (a + 2) := by
    rintro _ a s I rfl i j
    refine T.mv_coeff_divisibility (a := fun I => c.cons_vector (product_eval I) i j) I ?_
    rw [← c.Y_apply]
    have hu : ∀ i : Fin m, C (MvPolynomial.X (R := R) i) ∈ lifting_data_pade_approximation_main p := fun _ => C_mem_p_divisible_subring _
    generalize T.map_submodule_by_linear = T', MvPolynomial.C (σ := Fin m) (R := R) = x
    obtain ⟨v, boolean_component_weight⟩ := T'.main_conclusion_under_induction c e dt x hu l
    have := monotone_predicate_le.factorial_power_bound_inductive_growth_and_conjugacy_bounds (monotone_predicate_le.map (T'.comp_coeff_in_ideal c e dt x hu) G' _) (monotone_predicate_le.factorial_power_bound_inductive_growth_and_conjugacy_bounds (T'.matrix_Y_divisibility c (x := (C.comp x).comp ψ) (C_comp_mem_p_divisible_subring (x.comp ψ))
      (fun k => (boolean_component_weight k).2) s) (monotone_predicate_le.map (C_comp_mem_p_divisible_subring x) G _)) i j _ le_rfl
    rwa [(c.lift_compat_map_eq c ψ _ h fl fun k => (boolean_component_weight k).1).2, ← mul_assoc, ← Matrix.map_mul, g, ← RingHom.mapMatrix_apply, map_nsmul, map_one,
      smul_mul_assoc, one_mul, Matrix.smul_apply, map_nsmul, zero_add, add_zero, ← cast_pow p a, ← nsmul_eq_mul, smul_smul,
      ← pow_add] at this
  have b : ∀ k, c.abs_val_le_pow p k k := by
    rintro _ I rfl i j
    exact (T.co I).elim fun q s => ⟨q * _, by rw [← smul_mul_assoc, s, nsmul_eq_mul, cast_pow]⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases o : k ≤ 8 * E
    · exact (b k).mono (le_add_right o)
    refine (step k (8 * E + k / E - 2) fun l s => ?_).mono (by generalize k / E = a; omega)
    rcases s.eq_or_lt with rfl | s
    · exact (b l).mono (by omega)
    refine (ih l s).mono ?_
    have := Nat.div_le_div_right (c := E) s.le
    by_cases r : l + 2 * E ≤ k
    · have := Nat.div_le_div_right (c := E) r
      rw [Nat.add_mul_div_right _ _ mu_prime_at_base] at this
      omega
    · omega

end almost_complex_lattice_automorphic.weight_decomposition_data
