import Proofs.commutator_trace_nilpotence

namespace bilinear_form_shift_operator.N
open Matrix Module Finset

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev int_to_rat_coe : Matrix n n ℤ →+* Matrix n n ℚ := (Int.castRingHom ℚ).mapMatrix

theorem symmetric_rational_matrix_vanishes : Function.Injective (int_to_rat_coe (n := n)) := fun a b h => Matrix.ext fun i j => by
  simpa using congrFun (congrFun h i) j

theorem scalar_smul_map_commutes (c : ℤ) (a : Matrix n n ℤ) : int_to_rat_coe (c • a) = (c : ℚ) • int_to_rat_coe a := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

theorem clear {κ : Type} [Fintype κ] (f : κ → ℚ) :
    ∃ (m : ℤ) (c : κ → ℤ), m ≠ 0 ∧ ∀ k, (c k : ℚ) = m * f k := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) f
  choose c hc using hm
  exact ⟨m, c, nonZeroDivisors.ne_zero m.2, fun k => by simpa using hc k⟩

theorem param_matrix (W : Submodule ℚ (Matrix n n ℚ)) : ∃ e : n × n → Matrix n n ℤ, (∀ p, int_to_rat_coe (e p) ∈ W) ∧
    (∀ w, int_to_rat_coe w ∈ W → w = ∑ q : n × n, w q.1 q.2 • e q) ∧
    W ≤ Submodule.span ℚ (Set.range fun p => int_to_rat_coe (e p)) := by
  let φ : Matrix n n ℤ →ₗ[ℤ] (Matrix n n ℚ ⧸ W) :=
    (W.mkQ.toAddMonoidHom.comp (int_to_rat_coe (n := n)).toAddMonoidHom).toIntLinearMap
  have hφ : ∀ w, φ w = 0 ↔ int_to_rat_coe w ∈ W := fun w => Submodule.Quotient.mk_eq_zero W
  have : IsAddTorsionFree (Matrix n n ℚ ⧸ W) := .of_module_rat _
  obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  have h2 : ∀ w, int_to_rat_coe w ∈ W → w = ∑ q : n × n, w q.1 q.2 •
      (LinearMap.id - s ∘ₗ φ.rangeRestrict : _ →ₗ[ℤ] _) (single q.1 q.2 1) := fun w hw => by
    simp only [← map_smul, ← map_sum, smul_single, smul_eq_mul, mul_one]
    rw [Fintype.sum_prod_type' fun i j => single i j (w i j), ← matrix_eq_sum_single w, LinearMap.sub_apply, LinearMap.comp_apply,
      show φ.rangeRestrict w = 0 from Subtype.ext ((hφ w).2 hw), map_zero, sub_zero, LinearMap.id_apply]
  refine ⟨_, fun p => (hφ _).1 ?_, h2, fun y hy => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hs (φ.rangeRestrict _))).symm
  · obtain ⟨m, c, hm, hc⟩ := clear fun p : n × n => y p.1 p.2
    have e : int_to_rat_coe (of fun i j => c (i, j)) = (m : ℚ) • y := Matrix.ext fun i j => hc (i, j)
    rw [← Submodule.smul_mem_iff _ (show (m : ℚ) ≠ 0 from Int.cast_ne_zero.2 hm), ← e, h2 (of fun i j => c (i, j)) (e ▸ W.smul_mem _ hy), map_sum]
    exact sum_mem fun p _ => by
      rw [scalar_smul_map_commutes]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

structure lie_submodule_congruence_data (W : Submodule ℚ (Matrix n n ℚ)) (U : Set (Matrix n n ℤ)) (δ q : ℤ) : Prop where
  lie : ∀ a ∈ W, ∀ b ∈ W, a * b - b * a ∈ W
  lift_uniqueness_mod_p : W ≤ Submodule.span ℚ {z | ∃ a ∈ W, ∃ b ∈ W, z = a * b - b * a}
  unit : ∀ u ∈ U, IsCoprime u.det q
  top_divides_y0 : ∀ u ∈ U, ∀ a, int_to_rat_coe a ∈ W → ∃ b, int_to_rat_coe b ∈ W ∧ ∀ i j, q ∣ (u * a - b * u) i j
  sep : ∀ r, r ∣ q → ∀ x, int_to_rat_coe x ∈ W → (∀ u ∈ U, r ∣ (u * x).trace) → ∀ i j, r ∣ δ * x i j

theorem lie_submodule_congruence_data.mono {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : lie_submodule_congruence_data W U δ q) {r} (hr : r ∣ q) :
    lie_submodule_congruence_data W (insert 1 U) δ r where
  lie := h.lie
  lift_uniqueness_mod_p := h.lift_uniqueness_mod_p
  unit := Set.forall_mem_insert.2 ⟨by simp [isCoprime_one_left], fun u hu =>
    (h.unit u hu).of_isCoprime_of_dvd_right hr⟩
  top_divides_y0 := Set.forall_mem_insert.2 ⟨fun a ha => ⟨a, ha, by simp⟩, fun u hu a ha =>
    (h.top_divides_y0 u hu a ha).imp fun b hb => ⟨hb.1, fun i j => hr.trans (hb.2 i j)⟩⟩
  sep := fun s hs x hx hu => h.sep s (hs.trans hr) x hx fun u h => hu u (.inr h)

theorem lie_submodule_congruence_data.commutator_x {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : lie_submodule_congruence_data W U δ q) {e : n × n → Matrix n n ℤ}
    (he : W ≤ Submodule.span ℚ (Set.range fun p => int_to_rat_coe (e p))) {z} (hz : int_to_rat_coe z ∈ W) :
    ∃ (m : ℤ) (c : (n × n) × n × n → ℤ), m ≠ 0 ∧
      m • z = ∑ p, c p • (e p.1 * e p.2 - e p.2 * e p.1) := by
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 ((h.lift_uniqueness_mod_p.trans ((Submodule.span_le
    (p := Submodule.span ℚ (Set.range fun p : (n × n) × n × n => int_to_rat_coe (e p.1 * e p.2 - e p.2 * e p.1)))).2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      refine commutator_span_extension_integer_matrix_congruence ?_ (he ha) (he hb)
      rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
      exact Submodule.subset_span ⟨(p, p'), by simp only [map_sub, map_mul]⟩))) hz)
  obtain ⟨m, c, hm, hc⟩ := clear f
  exact ⟨m, c, hm, symmetric_rational_matrix_vanishes (by simp only [map_sum, scalar_smul_map_commutes, hc, ← hf, smul_sum, smul_smul])⟩

theorem lie_submodule_congruence_data.one_2 {W : Submodule ℚ (Matrix n n ℚ)} {U δ} {l a : ℕ} (hl : l.Prime)
    (h : lie_submodule_congruence_data W U δ ((l ^ a : ℕ) : ℤ)) (hU : U.Nonempty) {z} (hz : int_to_rat_coe z ∈ W) : ∃ u ∈ U, ∀ i j,
      ∃ α β, δ * z i j = α * (u * z).trace + β * (l ^ a : ℕ) := by
  obtain ⟨u, hu, hm⟩ := (measure fun u : Matrix n n ℤ =>
    Int.gcd (u * z).trace (l ^ a : ℕ)).wf.has_min U hU
  have k : ∀ t : ℤ, ∃ i, Int.gcd t (l ^ a : ℕ) = l ^ i := fun t =>
    ((Nat.dvd_prime_pow hl).1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right t _))).imp fun _ h => h.2
  refine ⟨u, hu, fun i j => ?_⟩
  obtain ⟨t, ht⟩ := h.sep _ (Int.gcd_dvd_right (u * z).trace _) z hz (fun v boolean_component_weight => by
    refine Dvd.dvd.trans (Int.natCast_dvd_natCast.2 ?_) (Int.gcd_dvd_left _ (l ^ a : ℕ))
    have : Int.gcd (u * z).trace (l ^ a : ℕ) ≤ Int.gcd (v * z).trace (l ^ a : ℕ) := not_lt.1 (hm v boolean_component_weight)
    obtain ⟨s, hs⟩ := k (u * z).trace
    obtain ⟨s', hs'⟩ := k (v * z).trace
    rw [hs, hs'] at this ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hl.one_lt).1 this)) i j
  exact ⟨Int.gcdA (u * z).trace (l ^ a : ℕ) * t, Int.gcdB (u * z).trace (l ^ a : ℕ) * t, by
    rw [ht, Int.gcd_eq_gcd_ab]; ring⟩

theorem index_type_constructor : ∃ c : ℕ, ∀ (W : Submodule ℚ (Matrix n n ℚ)) U δ (l a : ℕ) x (p : n × n), l.Prime →
    lie_submodule_congruence_data W U δ (l ^ a : ℕ) → U.Nonempty → int_to_rat_coe x ∈ W → (∀ w, int_to_rat_coe w ∈ W → ((l ^ a : ℕ) : ℤ) ∣ (w * x).trace) →
    ¬(l : ℤ) ∣ x p.1 p.2 → ((l ^ a : ℕ) : ℤ) ∣ (c.factorial * δ) ^ c := by
  by_contra! H
  choose W U δ l a x p hl h hU hx ht hp hc using H
  choose e e1 e2 g_inverse_lipschitz using fun c => param_matrix (W c)
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℤ, ∀ c, q c = (l c ^ a c : ℕ) := ⟨_, fun _ => rfl⟩
  let S : Submonoid (ℕ → ℤ) :=
    { carrier := {s | ∃ b i : ℕ, b ≠ 0 ∧ s = b * δ ^ i}
      one_mem' := ⟨1, 0, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨b, i, hb, rfl⟩ ⟨b', i', hb', rfl⟩
        exact ⟨b * b', i + i', mul_ne_zero hb hb', by push_cast; ring⟩ }
  obtain ⟨P, hP, poly_q, lie_adjoint_and_bilinear_forms⟩ := Ideal.exists_le_prime_disjoint (Ideal.span {q}) S (Set.disjoint_left.2 (by
    rintro _ hs ⟨b, i, hb, rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hs
    refine hc (b + i) (hq _ ▸ Dvd.dvd.trans ⟨t _, congrFun ht _⟩ ?_)
    rw [mul_pow]
    exact mul_dvd_mul (Dvd.dvd.pow (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega)))
      (by omega)) (pow_dvd_pow _ (by omega))))
  have key : ∀ s ∈ P, ∀ t : ℕ → ℤ, (∀ c, ∃ α β, t c = α * s c + β * q c) → t ∈ P := fun s hs t h => by
    choose α β h using h
    exact (funext h : t = α * s + β * q) ▸ add_mem (P.mul_mem_left _ hs)
      (P.mul_mem_left _ (poly_q (Ideal.mem_span_singleton_self q)))
  have uniqueness_implies_approximation : ∀ t : ℕ → ℤ, (∀ c, ((l c ^ a c : ℕ) : ℤ) ∣ t c) → t ∈ P := fun t h =>
    key 0 P.zero_mem t fun c => (h c).elim fun β e => ⟨0, β, by rw [e, hq]; ring⟩
  have cross_product_proportionality : ∀ t : ℕ → ℤ, (∀ c, IsCoprime (t c) (l c ^ a c : ℕ)) → t ∉ P := fun t h ht =>
    hP.one_notMem (key t ht 1 fun c => (h c).elim fun α h => h.elim fun β e => ⟨α, β, hq c ▸ e.symm⟩)
  let ev := fun c : ℕ => (Pi.evalRingHom (fun _ : ℕ => ℤ) c).mapMatrix (m := n)
  let shifted_finsupp_construction : (ℕ → Matrix n n ℤ) → Matrix n n (ℕ → ℤ) := fun w => of fun i j c => w c i j
  have ex : ∀ v w, (∀ c, ev c v = ev c w) → v = w := fun v w h =>
    Matrix.ext fun i j => funext fun c => congrFun (congrFun (h c) i) j
  have submatrix_2 : ∀ c (t : ℕ → ℤ) w, ev c (t • w) = t c • ev c w := fun _ _ _ => rfl
  have tr : ∀ c v w, (v * w).trace c = (ev c v * ev c w).trace := fun c v w => by
    rw [← map_mul]
    exact AddMonoidHom.map_trace (Pi.evalRingHom (fun _ : ℕ => ℤ) c) _
  have := affine_set P (fun b hb h => Set.disjoint_left.1 lie_adjoint_and_bilinear_forms h ⟨b, 0, hb, by simp⟩)
    (N := {w | ∀ c, int_to_rat_coe (ev c w) ∈ W c}) (U := {u | ∀ c, ev c u ∈ U c})
    (fun a ha b hb c => by
      simp only [map_sub, map_mul]
      exact (h c).lie _ (ha c) _ (hb c)) (e := fun p => shifted_finsupp_construction fun c => e c p) (fun p c => e1 c p)
    (fun w hw => ex _ _ fun c => by rw [map_sum]; exact e2 c _ (hw c))
    (fun z hz => by
      choose m f hm hf using fun c => (h c).commutator_x (g_inverse_lipschitz c) (hz c)
      refine ⟨m, mem_nonZeroDivisors_iff_right.2 fun t ht => funext fun c =>
        (mul_eq_zero.1 (congrFun ht c)).resolve_right (hm c), fun p c => f c p, ex _ _ fun c => ?_⟩
      rw [map_sum]
      refine (hf c).trans (sum_congr rfl fun p _ => ?_)
      rw [submatrix_2, map_sub, map_mul, map_mul]
      rfl)
    (fun u hu => ⟨cross_product_proportionality _ fun c => by
      rw [show u.det c = (ev c u).det from (Pi.evalRingHom (fun _ : ℕ => ℤ) c).map_det u]
      exact (h c).unit _ (hu c), fun a ha => by
        choose b hb hb' using fun c => (h c).top_divides_y0 _ (hu c) _ (ha c)
        refine ⟨shifted_finsupp_construction b, hb, fun i j => uniqueness_implies_approximation _ fun c => ?_⟩
        change _ ∣ ev c (u * a - shifted_finsupp_construction b * u) i j
        rw [map_sub, map_mul, map_mul]
        exact hb' c i j⟩)
    (fun z hz H i j => by
      choose u hu hu' using fun c => (h c).one_2 (hl c) (hU c) (hz c)
      exact (hP.mem_or_mem (key _ (H (shifted_finsupp_construction u) hu) (δ * z i j) fun c => by
        rw [tr, hq]; exact hu' c i j)).resolve_left
          fun h => Set.disjoint_left.1 lie_adjoint_and_bilinear_forms h ⟨1, 1, one_ne_zero, by simp⟩)
    (x := shifted_finsupp_construction x) hx fun w hw => uniqueness_implies_approximation _ fun c => tr c _ _ ▸ ht c _ (hw c)
  refine cross_product_proportionality (∑ r : n × n, (fun c => if p c = r then 1 else 0) * shifted_finsupp_construction x r.1 r.2) (fun c => ?_)
    (sum_mem fun r _ => P.mul_mem_left _ (this _ _))
  simp only [Finset.sum_apply, Pi.mul_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [Nat.cast_pow]
  exact (((Nat.prime_iff_prime_int.1 (hl c)).coprime_iff_not_dvd).2 (hp c)).symm.pow_right

theorem subpolynomial_counting_bound : ∃ c : ℕ, ∀ (W : Submodule ℚ (Matrix n n ℚ)) U δ q x, lie_submodule_congruence_data W U δ q → q ≠ 0 → int_to_rat_coe x ∈ W →
    (∀ w, int_to_rat_coe w ∈ W → q ∣ (w * x).trace) → ∀ i j, q ∣ (c.factorial * δ) ^ c * x i j := by
  obtain ⟨c, hc⟩ := index_type_constructor (n := n)
  refine ⟨c, fun W U δ q x h hq hx ht i j => Int.natAbs_dvd_natAbs.1
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun l a hl ha => Int.natCast_dvd.1 ?_)⟩
  replace ha := Int.natCast_dvd.2 ha
  replace ht := fun w hw => ha.trans (ht w hw)
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    by_cases hp : ∀ p : n × n, (l : ℤ) ∣ x p.1 p.2
    · choose y hy using hp
      obtain ⟨y, rfl⟩ : ∃ y : Matrix n n ℤ, x = (l : ℤ) • y :=
        ⟨of fun i j => y (i, j), Matrix.ext fun i j => hy (i, j)⟩
      have p_adic_prime_nonzero : (l : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hl.ne_zero
      rw [pow_succ', Nat.cast_mul] at ha ht ⊢
      rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
      refine mul_dvd_mul_left _ (ih y ((W.smul_mem_iff (Int.cast_ne_zero.2 p_adic_prime_nonzero)).1 (scalar_smul_map_commutes _ y ▸ hx))
        (dvd_of_mul_left_dvd ha) fun w hw => (mul_dvd_mul_iff_left p_adic_prime_nonzero).1 ?_)
      simpa only [mul_smul_comm, trace_smul, smul_eq_mul] using ht w hw
    · obtain ⟨p, hp⟩ := not_forall.1 hp
      exact (hc W _ δ l _ x p hl (h.mono ha) (Set.insert_nonempty _ _) hx ht hp).mul_right _

end bilinear_form_shift_operator.N
