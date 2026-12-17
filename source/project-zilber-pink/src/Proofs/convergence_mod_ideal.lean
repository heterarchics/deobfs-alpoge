import Mathlib

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Filter PowerSeries Nat
variable {A A' ι ι' : Type} [CommRing A] [CommRing A'] {m : ℕ}

def theta_function_properties_trace_identities_and_valuation_bounds (J : ℕ → Ideal A) (a : ι → A) (c : A) : Prop := ∀ k, ∀ᶠ s in atTop, c - ∑ i ∈ s, a i ∈ J k
def tends_to_zero_mod_ideal (J : ℕ → Ideal A) (a : ι → A) : Prop := ∀ k, ∀ᶠ i in cofinite, a i ∈ J k
section
variable {J : ℕ → Ideal A} {J' : ℕ → Ideal A'} {a b : ι → A} {c e : A}
theorem theta_function_properties_trace_identities_and_valuation_bounds.add (h : theta_function_properties_trace_identities_and_valuation_bounds J a c) (h' : theta_function_properties_trace_identities_and_valuation_bounds J b e) : theta_function_properties_trace_identities_and_valuation_bounds J (fun i => a i + b i) (c + e) := fun k =>
  ((h k).and (h' k)).mono fun s t => by rw [Finset.sum_add_distrib, add_sub_add_comm]; exact add_mem t.1 t.2
theorem theta_function_properties_trace_identities_and_valuation_bounds.map (h : theta_function_properties_trace_identities_and_valuation_bounds J a c) (f : A →+ A') (hf : ∀ k, ∀ z ∈ J k, f z ∈ J' k) : theta_function_properties_trace_identities_and_valuation_bounds J' (fun i => f (a i)) (f c) := fun k =>
  (h k).mono fun s t => by rw [← map_sum, ← map_sub]; exact hf k _ t
theorem theta_function_properties_trace_identities_and_valuation_bounds.mul (h : theta_function_properties_trace_identities_and_valuation_bounds J a c) (r : A) : theta_function_properties_trace_identities_and_valuation_bounds J (fun i => r * a i) (r * c) :=
  h.map (.mulLeft r) fun k _ => (J k).mul_mem_left r
theorem theta_function_properties_trace_identities_and_valuation_bounds.height_sum_le_bounded_arithmetic_instances_3 {s : Finset ι'} {a : ι' → ι → A} {c : ι' → A} (h : ∀ j, theta_function_properties_trace_identities_and_valuation_bounds J (a j) (c j)) :
    theta_function_properties_trace_identities_and_valuation_bounds J (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, c j) := fun k => ((eventually_all_finset s).2 fun j _ => h j k).mono fun t u => by
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]; exact sum_mem u
theorem theta_function_properties_trace_identities_and_valuation_bounds.lift_zero_mem (h : theta_function_properties_trace_identities_and_valuation_bounds J a c) {I : Ideal A} {k : ℕ} (l : J k ≤ I) {s : Finset ι} (hs : ∀ i ∉ s, a i ∈ I) :
    c - ∑ i ∈ s, a i ∈ I := by
  classical
  obtain ⟨t, h1, h2⟩ := ((h k).and (eventually_ge_atTop s)).exists
  rw [← Finset.sum_sdiff h2, ← sub_sub, sub_right_comm] at h1
  exact (I.sub_mem_iff_left (sum_mem fun i n => hs i (Finset.mem_sdiff.1 n).2)).1 (l h1)
theorem theta_function_properties_trace_identities_and_valuation_bounds.inj {g : ι' → ι} (hg : Function.Injective g) (z : ∀ i ∉ Set.range g, a i = 0) (h : theta_function_properties_trace_identities_and_valuation_bounds J (fun i => a (g i)) c) :
    theta_function_properties_trace_identities_and_valuation_bounds J a c := fun k => by
  have := (eventually_map (P := fun z => c - z ∈ J k) (m := fun s => ∑ i ∈ s, a (g i))).2 (h k)
  rwa [hg.map_atTop_finset_sum_eq z] at this
theorem hasSum_finite_support (s : Finset ι) (z : ∀ i ∉ s, a i = 0) : theta_function_properties_trace_identities_and_valuation_bounds J a (∑ i ∈ s, a i) := fun k => (eventually_ge_atTop s).mono
  fun t l => by rw [Finset.sum_subset l fun i _ => z i, sub_self]; exact zero_mem _
theorem tends_to_zero_mod_ideal.mul (h : tends_to_zero_mod_ideal J a) (b : ι → A) : tends_to_zero_mod_ideal J fun i => a i * b i := fun k => (h k).mono fun _ => (J k).mul_mem_right _
theorem eq_zero_of_mem_all_powers {I : Ideal A} [IsHausdorff I A] (h : ∀ k, c ∈ I ^ k) : c = 0 :=
  IsHausdorff.haus ‹_› c fun k => SModEq.zero.2 (by simpa using h k)
theorem cauchySeq_hasSum_of_precomplete {I : Ideal A} [IsPrecomplete I A] (h : tends_to_zero_mod_ideal (I ^ ·) a) : ∃ c, theta_function_properties_trace_identities_and_valuation_bounds (I ^ ·) a c := by
  classical
  have k : ∀ k t, Set.Finite.toFinset (h k) ≤ t → ∑ i ∈ t, a i - ∑ i ∈ Set.Finite.toFinset (h k), a i ∈ I ^ k := fun k t l => by
    rw [← Finset.sum_sdiff l, add_sub_cancel_right]
    exact sum_mem fun i n => not_not.1 (mt (Set.Finite.mem_toFinset (h k)).2 (Finset.mem_sdiff.1 n).2)
  obtain ⟨c, hc⟩ := IsPrecomplete.prec ‹_› (f := fun k => ∑ i ∈ Set.Finite.toFinset (h k), a i) fun l =>
    (SModEq.sub_mem.2 (by
      rw [smul_eq_mul, Ideal.mul_top]
      exact k _ _ (Set.Finite.toFinset_mono fun i n e => n (Ideal.pow_le_pow_right l e)))).symm
  refine ⟨c, fun n => (eventually_ge_atTop (Set.Finite.toFinset (h n))).mono fun t l => ?_⟩
  have := SModEq.sub_mem.1 (hc n).symm
  rw [smul_eq_mul, Ideal.mul_top] at this
  simpa only [sub_sub_sub_cancel_right] using sub_mem this (k n t l)
end
abbrev jacobian_criterion_structure (A : Type) [CommRing A] := Derivation ℤ A A
def mk_derivation_adic_completion_fundamentals (f : A →+ A) (h : ∀ a b, f (a * b) = a * f b + b * f a) : jacobian_criterion_structure A := Derivation.mk' f.toIntLinearMap h
theorem derivation_prod [DecidableEq ι] (δ : jacobian_criterion_structure A) (s : Finset ι) (f : ι → A) :
    δ (∏ i ∈ s, f i) = ∑ j ∈ s, (∏ i ∈ s.erase j, f i) * δ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, δ.leibniz, ih, Finset.erase_insert h, add_comm, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j n => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem n h).symm, Finset.prod_insert (mt Finset.mem_of_mem_erase h), mul_assoc]
    rfl

structure polynomial_function_family (A : Type) [CommRing A] where
  J : ℕ → Ideal A
  haus : ∀ a, (∀ k, a ∈ J k) → a = 0
  exists_compl_x : ∀ (ι : Type) (a : ι → A), tends_to_zero_mod_ideal J a → ∃ c, theta_function_properties_trace_identities_and_valuation_bounds J a c
  list_to_fin_function : ∀ (n : ℕ) (a : A), a * (n + 1) = 0 → a = 0
  π : A
  reg : ∀ a, π * a = 0 → a = 0
  q : ℕ → A
  hq : ∀ j, (j + 1)! • q j = π ^ j
  rational_theta_series : tends_to_zero_mod_ideal J q
namespace polynomial_function_family
variable (F : polynomial_function_family A) {F' : polynomial_function_family A'} {a b : ι → A} {c e : A}
theorem is_lift_unique (h : theta_function_properties_trace_identities_and_valuation_bounds F.J a c) (h' : theta_function_properties_trace_identities_and_valuation_bounds F.J a e) : c = e := sub_eq_zero.1 (F.haus _ fun k =>
  ((h k).and (h' k)).exists.elim fun s t => by simpa using sub_mem t.1 t.2)
include F in
theorem eq_of_forall_mul_equiv {n : ℕ} (h : n ≠ 0) (t : n • c = n • e) : c = e := by
  obtain ⟨n, rfl⟩ := exists_eq_succ_of_ne_zero h
  exact sub_eq_zero.1 (F.list_to_fin_function n _ (by rw [← cast_succ, mul_comm, ← nsmul_eq_mul, smul_sub, t, sub_self]))
theorem divisibility_lift_from_elements {r : A} (g : ∀ a, r * a = 0 → a = 0) (d : ∀ i, r ∣ a i) (n : ∀ k, ∀ᶠ i in cofinite, ∃ z ∈ F.J k, a i = r * z) :
    ∃ b, tends_to_zero_mod_ideal F.J b ∧ ∀ i, a i = r * b i := by
  choose b hb using d
  exact ⟨b, fun k => (n k).mono fun i ⟨z, l, t⟩ => sub_eq_zero.1 (g (z - b i) (by rw [mul_sub, ← t, ← hb, sub_self])) ▸ l, hb⟩
def divided_power_sequence : ℕ → A
  | 0 => 1
  | n + 1 => F.π * F.q n
theorem factorial_smul_divided_power : ∀ n, n ! • F.divided_power_sequence n = F.π ^ n
  | 0 => by simp [divided_power_sequence]
  | n + 1 => by rw [divided_power_sequence, ← mul_smul_comm, F.hq, _root_.pow_succ']
def co (I : Fin m → ℕ) : A := ∏ i, F.divided_power_sequence (I i)
theorem co_intertwining (I : Fin m → ℕ) : (∏ i, (I i)!) • F.co I = F.π ^ ∑ i, I i := by
  rw [co, ← Finset.prod_smul, ← Finset.prod_pow_eq_pow_sum]; simp only [factorial_smul_divided_power]
theorem tower_one_lower_bound {P : ℕ → Prop} (h : ∀ᶠ n in cofinite, P n) : ∀ᶠ I : Fin m → ℕ in cofinite, ∃ i, P (I i) :=
  (Set.Finite.pi' fun _ : Fin m => h).subset fun _ n i e => n ⟨i, e⟩
theorem cofinite_factorization_eventually (k : ℕ) : ∀ᶠ I : Fin m → ℕ in cofinite, I ≠ 0 ∧ ∃ z ∈ F.J k, F.co I = F.π * z := by
  have := F.rational_theta_series k
  rw [cofinite_eq_atTop] at this
  obtain ⟨N, h⟩ := eventually_atTop.1 this
  refine (tower_one_lower_bound (cofinite_eq_atTop ▸ eventually_gt_atTop N)).mono fun I ⟨i, l⟩ => ⟨fun e => by simp [e] at l, ?_⟩
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_lt l
  exact ⟨_, Ideal.mul_mem_right _ _ (h (N + n) le_self_add), by
    rw [co, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, divided_power_sequence, mul_assoc]⟩
theorem rho_exists : tends_to_zero_mod_ideal F.J (F.co (m := m)) := fun k => (F.cofinite_factorization_eventually k).mono fun _ ⟨_, _, l, e⟩ => e ▸ Ideal.mul_mem_left _ _ l
theorem determinant_of_identity_is_zero : F.co (0 : Fin m → ℕ) = 1 := Finset.prod_eq_one fun _ _ => rfl
theorem t_pow_r_eq : ∃ ρ : (Fin m → ℕ) → A, tends_to_zero_mod_ideal F.J ρ ∧ ∀ I, (if I = 0 then 0 else F.co I) = F.π * ρ I :=
  F.divisibility_lift_from_elements F.reg (fun I => by
    split_ifs with h
    · exact dvd_zero _
    obtain ⟨i, l⟩ := Function.ne_iff.1 h
    obtain ⟨n, e⟩ := exists_eq_succ_of_ne_zero l
    exact Dvd.dvd.trans ⟨_, congrArg F.divided_power_sequence e⟩ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    fun k => (F.cofinite_factorization_eventually k).mono fun I h => by rw [if_neg h.1]; exact h.2
def monomial_to_poly (u : Fin m → A) (I : Fin m → ℕ) : A := ∏ i, u i ^ I i
theorem monomial_at_zero_is_zero {I : Fin m → ℕ} (h : I ≠ 0) : monomial_to_poly (0 : Fin m → A) I = 0 :=
  (Function.ne_iff.1 h).elim fun i l => Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow l)
section
variable {ρ : (Fin m → ℕ) → A} (h : tends_to_zero_mod_ideal F.J ρ) (u : Fin m → A) (a : (Fin m → ℕ) → A)
def root_set_union : A := (F.exists_compl_x _ _ (h.mul fun I => monomial_to_poly u I * a I)).choose
theorem eval_series_congruence : theta_function_properties_trace_identities_and_valuation_bounds F.J (fun I => ρ I * (monomial_to_poly u I * a I)) (F.root_set_union h u a) := (F.exists_compl_x _ _ (h.mul fun I => monomial_to_poly u I * a I)).choose_spec
def S : ((Fin m → ℕ) → A) →ₗ[A] A where
  toFun := F.root_set_union F.rho_exists u
  map_add' a b := F.is_lift_unique (F.eval_series_congruence _ u _) (by simpa only [Pi.add_apply, mul_add] using (F.eval_series_congruence _ u a).add (F.eval_series_congruence _ u b))
  map_smul' r a := F.is_lift_unique (F.eval_series_congruence _ u _) (by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, RingHom.id_apply] using (F.eval_series_congruence _ u a).mul r)
theorem bounded_sum_inductive : theta_function_properties_trace_identities_and_valuation_bounds F.J (fun I => F.co I * (monomial_to_poly u I * a I)) (F.S u a) := F.eval_series_congruence F.rho_exists u a
theorem eval_series_zero_tuple : F.root_set_union h 0 a = ρ 0 * a 0 := (F.is_lift_unique (F.eval_series_congruence h 0 a) (hasSum_finite_support {0} fun I n => by
  rw [monomial_at_zero_is_zero (Finset.notMem_singleton.1 n), zero_mul, mul_zero])).trans (by simp [monomial_to_poly])
theorem S_zero_tuple : F.S 0 a = a 0 := (F.eval_series_zero_tuple F.rho_exists a).trans (by rw [determinant_of_identity_is_zero, one_mul])
theorem S_decomposition (e : ∀ I, (if I = 0 then 0 else F.co I) = F.π * ρ I) : F.S u a = a 0 + F.π * F.root_set_union h u a := by
  refine F.is_lift_unique (F.bounded_sum_inductive u a) ?_
  convert (hasSum_finite_support (a := fun I => if I = 0 then a 0 else 0) {0} fun I n => if_neg (Finset.notMem_singleton.1 n)).add
    ((F.eval_series_congruence h u a).mul F.π) using 2 with I
  · rw [← mul_assoc F.π, ← e]
    split_ifs with t
    · simp [t, determinant_of_identity_is_zero, monomial_to_poly]
    · rw [zero_add]
  · simp
theorem S_derivation_formula (δ : jacobian_criterion_structure A) (d : δ F.π = 0) (l : ∀ k, ∀ z ∈ F.J k, δ z ∈ F.J k) :
    δ (F.S u a) = F.S u (fun I => δ (a I)) + ∑ j, F.π * δ (u j) * F.S u fun I => a (I + Pi.single j 1) := by
  have z : ∀ I : Fin m → ℕ, δ (F.co I) = 0 := fun I => F.eq_of_forall_mul_equiv (Finset.prod_ne_zero_iff.2 fun i _ => factorial_ne_zero (I i)) (by
    rw [← map_nsmul, co_intertwining, δ.leibniz_pow, d, smul_zero, smul_zero, smul_zero])
  refine F.is_lift_unique ((F.bounded_sum_inductive u a).map δ.toLinearMap.toAddMonoidHom l) ?_
  convert (F.bounded_sum_inductive u fun I => δ (a I)).add (theta_function_properties_trace_identities_and_valuation_bounds.height_sum_le_bounded_arithmetic_instances_3 (a := fun j I => F.co I * ((∏ i ∈ Finset.univ.erase j, u i ^ I i) *
    (I j • u j ^ (I j - 1) • δ (u j)) * a I)) fun j => theta_function_properties_trace_identities_and_valuation_bounds.inj (add_left_injective (Pi.single j 1)) (fun I n => ?_) ?_)
    using 2 with I
  · change δ _ = _
    simp only [δ.leibniz, z, monomial_to_poly, derivation_prod, δ.leibniz_pow, smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · rw [show I j = 0 from by_contra fun t => n ⟨I - Pi.single j 1, funext fun i => by
      by_cases r : i = j <;> simp [r]; omega⟩, zero_smul, mul_zero, zero_mul, mul_zero]
  convert (F.bounded_sum_inductive u fun I => a (I + Pi.single j 1)).mul (F.π * δ (u j)) using 2 with I
  have p : ∀ f : Fin m → ℕ → A, ∏ i ∈ Finset.univ.erase j, f i ((I + Pi.single j 1 : Fin m → ℕ) i) =
      ∏ i ∈ Finset.univ.erase j, f i (I i) := fun f => Finset.prod_congr rfl fun i n => by simp [Finset.ne_of_mem_erase n]
  have r : (I j + 1) • F.divided_power_sequence (I j + 1) = F.π * F.divided_power_sequence (I j) := F.eq_of_forall_mul_equiv (factorial_ne_zero (I j)) (by
    rw [smul_smul, mul_comm, ← factorial_succ, factorial_smul_divided_power, ← mul_smul_comm, factorial_smul_divided_power, _root_.pow_succ'])
  rw [co, co, monomial_to_poly, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), p fun _ => F.divided_power_sequence, p fun i => (u i ^ ·)]
  simp only [Pi.add_apply, Pi.single_eq_same, add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul] at r ⊢
  linear_combination (∏ i ∈ Finset.univ.erase j, F.divided_power_sequence (I i)) * (∏ i ∈ Finset.univ.erase j, u i ^ I i) * u j ^ I j *
    δ (u j) * a (I + Pi.single j 1) * r
end
variable (F') in
structure compatible_subring_structure (Γ : Subring (A × A')) : Prop where
  cl : ∀ z : A × A', (∀ k, ∃ w ∈ Γ, z.1 - w.1 ∈ F.J k ∧ z.2 - w.2 ∈ F'.J k) → z ∈ Γ
  dp : ∀ n, (F.divided_power_sequence n, F'.divided_power_sequence n) ∈ Γ
variable {F} {Γ : Subring (A × A')} {u : Fin m → A} {u' : Fin m → A'} {a : (Fin m → ℕ) → A} {a' : (Fin m → ℕ) → A'}
theorem compatible_subring_structure.root_set_union (l : F.compatible_subring_structure F' Γ) {ρ ρ'} (h : tends_to_zero_mod_ideal F.J ρ) (h' : tends_to_zero_mod_ideal F'.J ρ') (r : ∀ I, (ρ I, ρ' I) ∈ Γ) (hu : ∀ i, (u i, u' i) ∈ Γ)
    (ha : ∀ I, (a I, a' I) ∈ Γ) : (F.root_set_union h u a, F'.root_set_union h' u' a') ∈ Γ := l.cl _ fun k =>
  ((F.eval_series_congruence h u a k).and (F'.eval_series_congruence h' u' a' k)).exists.elim fun s t => ⟨(∑ I ∈ s, _, ∑ I ∈ s, _), by
    rw [prod_mk_sum]
    refine sum_mem fun I _ => mul_mem (r I) (mul_mem (?_ : (monomial_to_poly u I, monomial_to_poly u' I) ∈ Γ) (ha I))
    rw [monomial_to_poly, monomial_to_poly, prod_mk_prod]; exact prod_mem fun i _ => pow_mem (hu i) _, t⟩
theorem compatible_subring_structure.S (l : F.compatible_subring_structure F' Γ) (hu : ∀ i, (u i, u' i) ∈ Γ) (ha : ∀ I, (a I, a' I) ∈ Γ) : (F.S u a, F'.S u' a') ∈ Γ :=
  l.root_set_union F.rho_exists F'.rho_exists (fun I => by rw [co, co, prod_mk_prod]; exact prod_mem fun i _ => l.dp _) hu ha
def to_onnf_abbrev (f : A →+* A') : Subring (A × A') := (f.comp (.fst _ _)).eqLocus (.snd _ _)
theorem relation_lifts_to_graph (f : A →+* A') (l : ∀ k, ∀ z ∈ F.J k, f z ∈ F'.J k) (e : f F.π = F'.π) : F.compatible_subring_structure F' (to_onnf_abbrev f) :=
  ⟨fun z h => sub_eq_zero.1 (F'.haus _ fun k => (h k).elim fun w t => by
    have := sub_mem (l k _ t.2.1) t.2.2
    rwa [map_sub, show f w.1 = w.2 from t.1, sub_sub_sub_cancel_right] at this), fun n =>
    F'.eq_of_forall_mul_equiv (factorial_ne_zero n) (show _ • f (F.divided_power_sequence n) = _ • F'.divided_power_sequence n by rw [← map_nsmul, factorial_smul_divided_power, factorial_smul_divided_power, map_pow, e])⟩

theorem power_series_ker_quotient {I : Ideal A} {f : A⟦X⟧} : f ∈ RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I)) ↔ ∀ n, coeff n f ∈ I := by
  simp only [RingHom.mem_ker, PowerSeries.ext_iff, coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
theorem constant_series_preserves_relation {b : ι → A} (h : tends_to_zero_mod_ideal F.J b) :
    tends_to_zero_mod_ideal (fun k => RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (F.J k)))) fun i => C (b i) := fun k => (h k).mono fun i t => by
  rw [RingHom.mem_ker, map_C, Ideal.Quotient.eq_zero_iff_mem.2 t, map_zero]
variable (F)
def embed_to_r_vector : polynomial_function_family A⟦X⟧ where
  J k := RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (F.J k)))
  haus _ h := PowerSeries.ext fun n => F.haus _ fun k => power_series_ker_quotient.1 (h k) n
  exists_compl_x ι a h := by
    choose c hc using fun n => F.exists_compl_x ι (fun i => coeff n (a i)) fun k => (h k).mono fun i t => power_series_ker_quotient.1 t n
    refine ⟨PowerSeries.mk c, fun k => (eventually_ge_atTop (Set.Finite.toFinset (h k))).mono fun s l => power_series_ker_quotient.2 fun n => ?_⟩
    rw [map_sub, map_sum, coeff_mk]
    exact (hc n).lift_zero_mem le_rfl fun i t => power_series_ker_quotient.1 (not_not.1 (mt (Set.Finite.mem_toFinset (h k)).2 (mt (@l i) t))) n
  list_to_fin_function n a h := PowerSeries.ext fun j => F.list_to_fin_function n _ (by
    rw [← cast_succ, ← coeff_mul_C, map_natCast, cast_succ, h, map_zero])
  π := C F.π
  reg a h := PowerSeries.ext fun j => F.reg _ (by rw [← coeff_C_mul, h, map_zero])
  q n := C (F.q n)
  hq n := by rw [← map_nsmul, F.hq, map_pow]
  rational_theta_series := constant_series_preserves_relation F.rational_theta_series
def col_diag_commute : jacobian_criterion_structure A⟦X⟧ := mk_derivation_adic_completion_fundamentals (derivative (R := A)).toLinearMap.toAddMonoidHom derivative.leibniz
theorem derivative_of_constant_derivation_leibniz_expansion (a : A) : col_diag_commute (C a) = 0 := derivative_C
theorem derivative_of_X : col_diag_commute (X : A⟦X⟧) = 1 := derivative_X
theorem derivative_preserves_ideals (k : ℕ) : ∀ z ∈ F.embed_to_r_vector.J k, col_diag_commute z ∈ F.embed_to_r_vector.J k := fun z h => power_series_ker_quotient.2 fun n =>
  (congrArg (· ∈ F.J k) (coeff_derivative z n)).mpr (Ideal.mul_mem_right _ _ (power_series_ker_quotient.1 h _))
theorem constant_coeff_relation : F.embed_to_r_vector.compatible_subring_structure F (to_onnf_abbrev constantCoeff) := relation_lifts_to_graph _ (fun _ _ h => by simpa using power_series_ker_quotient.1 h 0) (constantCoeff_C _)
def ev : Subring (A⟦X⟧ × A) := ⨅ k, (Polynomial.coeToPowerSeries.ringHom.prod (Polynomial.evalRingHom 1)).range.comap
  ((PowerSeries.map (Ideal.Quotient.mk (F.J k))).prodMap (Ideal.Quotient.mk _))
theorem ev_C (a : A) : (C a, a) ∈ F.ev := Subring.mem_iInf.2 fun k => ⟨.C (Ideal.Quotient.mk _ a), by simp⟩
theorem ev_coeff : (X, 1) ∈ F.ev := Subring.mem_iInf.2 fun k => ⟨.X, by simp⟩
theorem main_bad_prime_application : F.embed_to_r_vector.compatible_subring_structure F F.ev := ⟨fun z h => Subring.mem_iInf.2 fun k => (h k).elim fun w t =>
    (Subring.mem_iInf.1 t.1 k).imp fun _ e => e.trans (Prod.ext ((RingHom.sub_mem_ker_iff _).1 t.2.1).symm
      (Ideal.Quotient.eq.2 t.2.2).symm), fun n => by
  cases n with
  | zero => exact one_mem _
  | succ n => exact mul_mem (F.ev_C _) (F.ev_C _)⟩
theorem eval_constant_coeff (h : (0, c) ∈ F.ev) : c = 0 := F.haus _ fun k => (Subring.mem_iInf.1 h k).elim fun P e => by
  obtain rfl : P = 0 := by simpa using congrArg Prod.fst e
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using (congrArg Prod.snd e).symm)
include F in
theorem integrable_zero_2 {g : ι → A⟦X⟧} (h0 : ∀ i, constantCoeff (g i) = 0) (h : ∀ I : Ideal A⟦X⟧, (∀ i, g i ∈ I) → ∀ i, col_diag_commute (g i) ∈ I)
    (i : ι) : g i = 0 := by
  have : ∀ n i, X ^ n ∣ g i := fun n => by
    induction n with
    | zero => exact fun _ => one_dvd _
    | succ n ih =>
      refine fun i => X_pow_dvd_iff.2 fun j l => ?_
      cases j with
      | zero => simpa using h0 i
      | succ j => exact F.list_to_fin_function j _ ((coeff_derivative _ j).symm.trans (X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
          (h _ (fun i => Ideal.mem_span_singleton.2 (ih i)) i)) j (by omega)))
  exact PowerSeries.ext fun n => X_pow_dvd_iff.1 (this _ i) n n.lt_succ_self
end polynomial_function_family

end almost_complex_lattice_automorphic.weight_decomposition_data
