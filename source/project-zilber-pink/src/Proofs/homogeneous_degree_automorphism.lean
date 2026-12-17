import Mathlib
import Proofs.integral_extn_automorphism
import Proofs.integral_closure_localization

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism
open almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism

section h_section_52
variable {R X : Type} [CommRing R] [MulAction ℂˣ X] (ev : X → R →+* ℂ)

def is_homogeneous_component (j : ℕ) (f : R) : Prop := ∀ (s : ℂˣ) (x : X), ev (s • x) f = s.1 ^ j * ev x f

variable {ev}
theorem zero_is_homogeneous_integral_extension_automorphism (j : ℕ) : is_homogeneous_component ev j (0 : R) := fun s x => by simp
theorem homogeneous_sum_is_homogeneous_integral_extension_automorphism {j : ℕ} {f g : R} (hf : is_homogeneous_component ev j f) (hg : is_homogeneous_component ev j g) : is_homogeneous_component ev j (f + g) :=
  fun s x => by rw [map_add, map_add, hf, hg]; ring
theorem homogeneous_neg_is_homogeneous {j : ℕ} {f : R} (hf : is_homogeneous_component ev j f) : is_homogeneous_component ev j (-f) :=
  fun s x => by rw [map_neg, map_neg, hf]; ring
theorem homogeneous_product_degree_add {j k : ℕ} {f g : R} (hf : is_homogeneous_component ev j f) (hg : is_homogeneous_component ev k g) : is_homogeneous_component ev (j + k) (f * g) :=
  fun s x => by rw [map_mul, map_mul, hf, hg]; ring
theorem one_is_homogeneous_zero_integral_extension_automorphism : is_homogeneous_component ev 0 (1 : R) := fun s x => by simp
theorem homogeneous_pow_degree_mul_integral_extension_automorphism {j : ℕ} {f : R} (hf : is_homogeneous_component ev j f) (n : ℕ) : is_homogeneous_component ev (j * n) (f ^ n) :=
  fun s x => by rw [map_pow, map_pow, hf, mul_pow, ← pow_mul]

theorem polynomial_vanishes_on_nonzero_is_zero (P : Polynomial ℂ) (h : ∀ s : ℂ, s ≠ 0 → P.eval s = 0) : P = 0 :=
  P.eq_zero_of_infinite_isRoot ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => h s hs)

variable (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
include hind

theorem graded_sum_degree_component_zero {α : Type} (S : Finset α) (deg : α → ℕ) (u : α → R) (hu : ∀ t ∈ S, is_homogeneous_component ev (deg t) (u t))
    (h0 : ∑ t ∈ S, u t = 0) (e : ℕ) : ∑ t ∈ S, (if deg t = e then u t else 0) = 0 := by
  classical
  apply hind; intro x
  have hP := polynomial_vanishes_on_nonzero_is_zero (∑ t ∈ S, Polynomial.C (ev x (u t)) * Polynomial.X ^ deg t) (fun s hs => by
    have h1 := congrArg (ev (Units.mk0 s hs • x)) h0
    rw [map_sum, map_zero] at h1
    rw [← h1, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hu t ht, Units.val_mk0]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring)
  have h2 := congrArg (fun P => Polynomial.coeff P e) hP
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h2
  rw [map_sum, ← h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : deg t = e
  · simp [h]
  · rw [if_neg h, if_neg (fun h' : e = deg t => h h'.symm), map_zero]

theorem finsupp_graded_unique_degree (a : ℕ →₀ R) (ha : ∀ d, is_homogeneous_component ev d (a d)) {j : ℕ} (hf : is_homogeneous_component ev j (a.sum fun _ v => v)) :
    ∀ e, e ≠ j → a e = 0 := by
  classical
  intro e he
  have h := graded_sum_degree_component_zero hind (Finset.insertNone a.support) (fun o => o.elim j id)
    (fun o => o.elim (-(a.sum fun _ v => v)) (fun d => a d)) ?_ ?_ e
  · rw [Finset.sum_insertNone] at h
    change (if j = e then -(a.sum fun _ v => v) else 0) + ∑ d ∈ a.support, (if d = e then a d else 0) = 0 at h
    rw [if_neg (Ne.symm he), zero_add, Finset.sum_ite_eq'] at h
    split_ifs at h with h'
    · exact h
    · exact Finsupp.notMem_support_iff.1 h'
  · intro t _
    cases t with
    | none => exact homogeneous_neg_is_homogeneous hf
    | some d => exact ha d
  · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some, Finsupp.sum]; ring

theorem finsupp_graded_sum_equals_component (a : ℕ →₀ R) (ha : ∀ d, is_homogeneous_component ev d (a d)) {j : ℕ} (hf : is_homogeneous_component ev j (a.sum fun _ v => v)) :
    (a.sum fun _ v => v) = a j :=
  Finsupp.sum_eq_single j (fun d _ hd => finsupp_graded_unique_degree hind a ha hf d hd) (fun _ => rfl)

theorem graded_divisibility_cancellation [IsDomain R] (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, is_homogeneous_component ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    {r g' : R} {j' E : ℕ} (hg : is_homogeneous_component ev j' g') (kernel_nonzero : g' ≠ 0) (place_log_norm_eq : is_homogeneous_component ev (E + j') (r * g')) : is_homogeneous_component ev E r := by
  classical
  obtain ⟨N, h, hh, rfl⟩ := hgr r
  have hk : ∀ k ∈ Finset.range N, k ≠ E → h k = 0 := by
    intro k hk h_k_le_card
    have hs := graded_sum_degree_component_zero hind (Finset.insertNone (Finset.range N)) (fun o => o.elim (E + j') (fun k => k + j'))
      (fun o => o.elim (-((∑ k ∈ Finset.range N, h k) * g')) (fun k => h k * g')) ?_ ?_ (k + j')
    · rw [Finset.sum_insertNone] at hs
      simp only [Option.elim_none, Option.elim_some, add_left_inj] at hs
      simp only [Ne.symm h_k_le_card, if_false, zero_add, Finset.sum_ite_eq', hk, if_true] at hs
      exact (mul_eq_zero.1 hs).resolve_right kernel_nonzero
    · intro t _
      cases t with
      | none => exact homogeneous_neg_is_homogeneous place_log_norm_eq
      | some k' => exact homogeneous_product_degree_add (hh k') hg
    · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some]; rw [Finset.sum_mul]; ring
  have : ∑ k ∈ Finset.range N, h k = ∑ k ∈ Finset.range N, (if k = E then h k else 0) :=
    Finset.sum_congr rfl fun k hk' => by
      split_ifs with h1
      · rfl
      · exact hk k hk' h1
  rw [this, Finset.sum_ite_eq']
  split_ifs
  · exact hh E
  · exact zero_is_homogeneous_integral_extension_automorphism E

end h_section_52

theorem subring_closure_graded_decomposition {R : Type} [CommRing R] (G : ℕ → AddSubgroup R)
    (hmul : ∀ d e x y, x ∈ G d → y ∈ G e → x * y ∈ G (d + e)) (h1 : (1 : R) ∈ G 0) {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, x ∈ G d) {x : R} (hx : x ∈ Subring.closure s) :
    ∃ a : ℕ →₀ R, (∀ d, a d ∈ G d) ∧ (a.sum fun _ v => v) = x := by
  classical
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd⟩ := hs x hx
    refine ⟨Finsupp.single d x, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ hd
    · exact zero_mem _
  | zero => exact ⟨0, fun _ => zero_mem _, Finsupp.sum_zero_index⟩
  | one =>
    refine ⟨Finsupp.single 0 1, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ h1
    · exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, fun d => add_mem (ha d) (hb d), Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨-a, fun d => neg_mem (ha d), ?_⟩
    rw [Finsupp.sum_neg_index (fun _ => rfl)]; simp [Finsupp.sum]
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨∑ d ∈ a.support, ∑ e ∈ b.support, Finsupp.single (d + e) (a d * b e), fun n => ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]; refine sum_mem fun d _ => ?_
      rw [Finsupp.finsetSum_apply]; refine sum_mem fun e _ => ?_
      rw [Finsupp.single_apply]; split_ifs with h
      · exact h ▸ hmul d e _ _ (ha d) (hb e)
      · exact zero_mem _
    · have key : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ R), (∑ i ∈ s, g i).sum (fun _ v => v) = ∑ i ∈ s, (g i).sum (fun _ v => v) :=
        fun s g => (Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)).symm
      rw [key]
      refine (Finset.sum_congr rfl fun d _ => ?_).trans (Finset.sum_mul_sum _ _ _ _).symm
      rw [key]
      exact Finset.sum_congr rfl fun e _ => Finsupp.sum_single_index rfl

section section_name_65
variable {R X Ω F : Type} [CommRing R] [IsDomain R] [MulAction ℂˣ X] {ev : X → R →+* ℂ} [Field Ω] [Algebra R Ω]
  [IsFractionRing R Ω] [Field F] {Φ : F →+* Ω} {A : Subring R} {definable_by_bounded_degree_polynomials : Subring F} {z : R}

theorem monic_polynomial_eval2_expansion {S B : Type} [CommRing S] [CommRing B] (φ : S →+* B) (n : ℕ) (c : ℕ → S) (x : B) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval₂ φ x =
      x ^ n + ∑ k ∈ Finset.range n, φ (c k) * x ^ k := by
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  rw [Fin.sum_univ_eq_sum_range (fun k => φ (c k) * x ^ k) n]

theorem monic_polynomial_is_monic_integral_extension_automorphism {S : Type} [CommRing S] (n : ℕ) (c : ℕ → S) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem integral_closure_membership_iff_integral_extension_automorphism (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (h1f : ∀ a ∈ definable_by_bounded_degree_polynomials, ∃ j, ∃ f ∈ A, is_homogeneous_component ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    (h_frobenius_defect_eq : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, is_homogeneous_component ev d (b d) ∧ ∃ w ∈ definable_by_bounded_degree_polynomials, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f) (a : F) :
    a ∈ definable_by_bounded_degree_polynomials ↔ ∃ j, ∃ f ∈ A, is_homogeneous_component ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  refine ⟨h1f a, fun ⟨j, f, hfA, hfd, hfe⟩ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := h_frobenius_defect_eq f hfA
  rw [finsupp_graded_sum_equals_component hind b (fun d => (hb d).1) hfd] at hfe
  obtain ⟨w, hw, hwe⟩ := (hb j).2
  have : Φ w = Φ a := mul_right_cancel₀ (pow_ne_zero j hz) (hwe.trans hfe.symm)
  exact hΦ this ▸ hw

theorem integral_element_lift_integral_extension_automorphism [IsIntegrallyClosed R] (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
    (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, is_homogeneous_component ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    (hz : algebraMap R Ω z ≠ 0) (h_z_in_analytic : z ∈ A) (h_extra_45 : is_homogeneous_component ev 1 z)
    (hr : ∀ a, ∃ j f g, is_homogeneous_component ev j f ∧ is_homogeneous_component ev j g ∧ Φ a = algebraMap R Ω f / algebraMap R Ω g)
    (h1f : ∀ a ∈ definable_by_bounded_degree_polynomials, ∃ j, ∃ f ∈ A, is_homogeneous_component ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    {a : F} (ha : IsIntegral definable_by_bounded_degree_polynomials a) :
    ∃ j f, IsIntegral A f ∧ is_homogeneous_component ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  classical
  obtain ⟨p, hp, hpa⟩ := ha
  set n := p.natDegree with hn
  choose e g hgA hgd independent_on_Z using fun k => h1f (p.coeff k).1 (p.coeff k).2
  set E := ∑ k ∈ Finset.range (n + 1), e k with h_e_def_2
  have hE : ∀ k, k < n + 1 → e k ≤ E := fun k hk =>
    Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
  set g' : ℕ → R := fun k => g k * z ^ (E * (n - k) - e k) with hg'
  have g_prime_in_set : ∀ k, g' k ∈ A := fun k => mul_mem (hgA k) (pow_mem h_z_in_analytic _)
  have h_deriv_val : ∀ k, k < n → Φ (p.coeff k).1 * algebraMap R Ω z ^ (E * (n - k)) = algebraMap R Ω (g' k) := by
    intro k hk
    have h1 : e k ≤ E * (n - k) := (hE k (by omega)).trans (Nat.le_mul_of_pos_right E (by omega))
    rw [hg', map_mul, map_pow, ← independent_on_Z k, mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]
  have homogeneous_form_eval_diophantine_approximation_main_2 : Φ (Polynomial.eval₂ (algebraMap definable_by_bounded_degree_polynomials F) a p) = 0 := by rw [hpa, map_zero]
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ, ← hn] at homogeneous_form_eval_diophantine_approximation_main_2
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ x : definable_by_bounded_degree_polynomials, algebraMap definable_by_bounded_degree_polynomials F x = x.1 := fun _ => rfl
  simp only [implies_hecke_eigenvec_and_sl2_triple_3, map_mul, map_pow] at homogeneous_form_eval_diophantine_approximation_main_2
  set c := Φ a * algebraMap R Ω z ^ E with hc
  have hce : c ^ n + ∑ k ∈ Finset.range n, algebraMap R Ω (g' k) * c ^ k = 0 := by
    have h2 := congrArg (· * algebraMap R Ω z ^ (E * n)) homogeneous_form_eval_diophantine_approximation_main_2
    simp only [zero_mul, add_mul, Finset.sum_mul] at h2
    rw [← h2, add_comm (c ^ n)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [← h_deriv_val k hk']
      have h3 : E * n = E * (n - k) + E * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [h3, pow_add, hc, mul_pow, ← pow_mul]; ring
    · rw [hp.coeff_natDegree, hc, mul_pow, ← pow_mul, mul_comm E n]; simp
  set combined_param : ℕ → A := fun k => ⟨g' k, g_prime_in_set k⟩ with hermitian_matrix_eq
  have hqc : (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (combined_param k) * Polynomial.X ^ (k : ℕ)).eval₂
      ((algebraMap R Ω).comp (algebraMap A R)) c = 0 := by
    rw [monic_polynomial_eval2_expansion]; exact hce
  have hcR : IsIntegral R c := ⟨_, (monic_polynomial_is_monic_integral_extension_automorphism n combined_param).map (algebraMap A R), by rw [Polynomial.eval₂_map]; exact hqc⟩
  obtain ⟨r, hr'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := Ω)).1 hcR
  have r_le_a_prime : IsIntegral A r := ⟨_, monic_polynomial_is_monic_integral_extension_automorphism n combined_param, by
    apply IsFractionRing.injective R Ω
    rw [map_zero, Polynomial.hom_eval₂, hr']; exact hqc⟩
  refine ⟨E, r, r_le_a_prime, ?_, hr'.symm⟩
  obtain ⟨j', f', g'', hf', h_in_radical, hfg⟩ := hr a
  by_cases h0 : g'' = 0
  · have : r = 0 := by
      apply IsFractionRing.injective R Ω; rw [hr', map_zero, hc, hfg, h0]; simp
    rw [this]; exact zero_is_homogeneous_integral_extension_automorphism E
  · apply graded_divisibility_cancellation hind hgr h_in_radical h0
    have kernel_nonzero : algebraMap R Ω g'' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Ω)).2 h0
    have : r * g'' = f' * z ^ E := IsFractionRing.injective R Ω (by
      rw [map_mul, map_mul, hr', map_pow, hc, hfg]; field_simp)
    have h_z_bounded : is_homogeneous_component ev E (z ^ E) := by have := homogeneous_pow_degree_mul_integral_extension_automorphism h_extra_45 E; rwa [one_mul] at this
    rw [this, add_comm]; exact homogeneous_product_degree_add hf' h_z_bounded

theorem integral_from_scaled_ring_element (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (h_frobenius_defect_eq : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, is_homogeneous_component ev d (b d) ∧ ∃ w ∈ definable_by_bounded_degree_polynomials, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f)
    {a : F} {j : ℕ} {f : R} (hfA : IsIntegral A f) (hfd : is_homogeneous_component ev j f) (hfe : Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f) :
    IsIntegral definable_by_bounded_degree_polynomials a := by
  classical
  obtain ⟨p, hp, hpf⟩ := hfA
  set n := p.natDegree with hn
  choose b hb hbs using fun k => h_frobenius_defect_eq (p.coeff k).1 (p.coeff k).2
  have hsplit := graded_sum_degree_component_zero hind ((Finset.range (n + 1)).sigma fun k => (b k).support) (fun t => t.2 + j * t.1)
    (fun t => b t.1 t.2 * f ^ t.1) (fun t _ => homogeneous_product_degree_add (hb t.1 t.2).1 (homogeneous_pow_degree_mul_integral_extension_automorphism hfd t.1)) ?_ (j * n)
  · rw [Finset.sum_sigma] at hsplit
    have hH : ∑ k ∈ Finset.range (n + 1), b k (j * (n - k)) * f ^ k = 0 := by
      rw [← hsplit]; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk']
      rw [Finset.sum_eq_single (j * (n - k))]
      · rw [if_pos hjn.symm]
      · intro d _ hd; rw [if_neg]; intro h; exact hd (Nat.add_right_cancel (h.trans hjn))
      · intro hnot; rw [Finsupp.notMem_support_iff.1 hnot]; simp
    have h1 : ((b n).sum fun _ v => v) = 1 := by rw [hbs n, hn, hp.coeff_natDegree]; rfl
    have hn1 : b n 0 = 1 := (finsupp_graded_sum_equals_component hind (b n) (fun d => (hb n d).1) (h1 ▸ one_is_homogeneous_zero_integral_extension_automorphism)).symm.trans h1
    choose w hw hwe using fun k => (hb k (j * (n - k))).2
    set nat_matrix_to_int : ℕ → definable_by_bounded_degree_polynomials := fun k => ⟨w k, hw k⟩ with h_intro_33
    refine ⟨_, monic_polynomial_is_monic_integral_extension_automorphism n nat_matrix_to_int, ?_⟩
    apply hΦ
    rw [map_zero, monic_polynomial_eval2_expansion]
    have h_z_eq_neg_sum : algebraMap R Ω z ^ (j * n) ≠ 0 := pow_ne_zero _ hz
    apply mul_right_cancel₀ h_z_eq_neg_sum
    have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ x : definable_by_bounded_degree_polynomials, algebraMap definable_by_bounded_degree_polynomials F x = x.1 := fun _ => rfl
    simp only [zero_mul, implies_hecke_eigenvec_and_sl2_triple_3, h_intro_33, map_add, map_sum, map_mul, map_pow]
    rw [← map_zero (algebraMap R Ω), ← hH, Finset.sum_range_succ, map_add, map_sum, Nat.sub_self, mul_zero, hn1,
      one_mul, add_mul, Finset.sum_mul, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [map_mul, map_pow, ← hwe k, ← hfe]
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [hjn, pow_add, mul_pow, ← pow_mul]; ring
    · rw [map_pow, ← hfe, mul_pow, ← pow_mul]
  · rw [Finset.sum_sigma, Polynomial.eval₂_eq_sum_range] at *
    rw [← hpf]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [← Finset.sum_mul]; congr 1; exact hbs k


def integral_closure_subring_integral_extension_automorphism_3 (ev : X → R →+* ℂ) (Φ : F →+* Ω) (A : Subring R) (z : R) (h_z_in_analytic : z ∈ A) (h_extra_45 : is_homogeneous_component ev 1 z) : Subring F where
  carrier := {a | ∃ j, ∃ f ∈ A, is_homogeneous_component ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f}
  mul_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', coroot_commutes_with_other_e⟩
    exact ⟨j + k, f * g, mul_mem hf hg, homogeneous_product_degree_add hd hd', by rw [map_mul, map_mul, pow_add, ← he, ← coroot_commutes_with_other_e]; ring⟩
  one_mem' := ⟨0, 1, one_mem _, one_is_homogeneous_zero_integral_extension_automorphism, by simp⟩
  add_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', coroot_commutes_with_other_e⟩
    have null_space_span_bound_bounded_integral_element : is_homogeneous_component ev k (z ^ k) := by have := homogeneous_pow_degree_mul_integral_extension_automorphism h_extra_45 k; rwa [one_mul] at this
    have h_val_cj_eq_cprime : is_homogeneous_component ev j (z ^ j) := by have := homogeneous_pow_degree_mul_integral_extension_automorphism h_extra_45 j; rwa [one_mul] at this
    refine ⟨j + k, f * z ^ k + g * z ^ j, add_mem (mul_mem hf (pow_mem h_z_in_analytic k)) (mul_mem hg (pow_mem h_z_in_analytic j)),
      homogeneous_sum_is_homogeneous_integral_extension_automorphism (homogeneous_product_degree_add hd null_space_span_bound_bounded_integral_element) ?_, ?_⟩
    · rw [add_comm j k]; exact homogeneous_product_degree_add hd' h_val_cj_eq_cprime
    · rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← he, ← coroot_commutes_with_other_e, pow_add]; ring
  zero_mem' := ⟨0, 0, zero_mem _, zero_is_homogeneous_integral_extension_automorphism 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, f, hf, hd, he⟩
    exact ⟨j, -f, neg_mem hf, homogeneous_neg_is_homogeneous hd, by rw [map_neg, map_neg, ← he]; ring⟩

def graded_piece_add_subgroup (ev : X → R →+* ℂ) (Φ : F →+* Ω) (definable_by_bounded_degree_polynomials : Subring F) (z : R) (d : ℕ) : AddSubgroup R where
  carrier := {r | is_homogeneous_component ev d r ∧ ∃ w ∈ definable_by_bounded_degree_polynomials, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω r}
  zero_mem' := ⟨zero_is_homogeneous_integral_extension_automorphism d, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro r r' ⟨hd, w, hw, he⟩ ⟨hd', w', hw', coroot_commutes_with_other_e⟩
    exact ⟨homogeneous_sum_is_homogeneous_integral_extension_automorphism hd hd', w + w', add_mem hw hw', by rw [map_add, map_add, ← he, ← coroot_commutes_with_other_e]; ring⟩
  neg_mem' := by
    rintro r ⟨hd, w, hw, he⟩
    exact ⟨homogeneous_neg_is_homogeneous hd, -w, neg_mem hw, by rw [map_neg, map_neg, ← he]; ring⟩

theorem graded_piece_mul_closure (d e : ℕ) (x y : R) (hx : x ∈ graded_piece_add_subgroup ev Φ definable_by_bounded_degree_polynomials z d) (hy : y ∈ graded_piece_add_subgroup ev Φ definable_by_bounded_degree_polynomials z e) :
    x * y ∈ graded_piece_add_subgroup ev Φ definable_by_bounded_degree_polynomials z (d + e) := by
  obtain ⟨hd, w, hw, he⟩ := hx; obtain ⟨hd', w', hw', coroot_commutes_with_other_e⟩ := hy
  exact ⟨homogeneous_product_degree_add hd hd', w * w', mul_mem hw hw', by rw [map_mul, map_mul, pow_add, ← he, ← coroot_commutes_with_other_e]; ring⟩

theorem one_in_zero_graded_piece : (1 : R) ∈ graded_piece_add_subgroup ev Φ definable_by_bounded_degree_polynomials z 0 := ⟨one_is_homogeneous_zero_integral_extension_automorphism, 1, one_mem _, by simp⟩

end section_name_65

section germ_bijection_existence
variable {T : arithmetic_galois_representation_data.structure_equiv_lift}

theorem ev_degree_iff_t_degree {j : ℕ} {f : T.R} : is_homogeneous_component (fun x => (T.ev x).toRingHom) j f ↔ T.cyclic_vector_property_cartan_subalgebra_spectral j f := Iff.rfl

theorem evaluation_faithful_integral_extension_automorphism (g : T.R) (hg : ∀ x, (T.ev x).toRingHom g = 0) : g = 0 := by
  by_contra kernel_nonzero
  have h1 : LinearIndepOn arithmetic_galois_representation_data.algebraic_closure_Q_in_C id ({g} : Set T.R) := (linearIndepOn_singleton_iff arithmetic_galois_representation_data.algebraic_closure_Q_in_C).2 kernel_nonzero
  exact (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1) (funext fun x => hg x)

theorem graded_decomposition_exists (f : T.R) : ∃ (N : ℕ) (g : ℕ → T.R), (∀ j, is_homogeneous_component (fun x => (T.ev x).toRingHom) j (g j)) ∧
    f = ∑ j ∈ Finset.range N, g j := T.to_onnf_abbrev f

theorem algebra_map_has_degree_zero (c : arithmetic_galois_representation_data.algebraic_closure_Q_in_C) : is_homogeneous_component (fun x => (T.ev x).toRingHom) 0 (algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C T.R c) := fun s x => by
  show T.ev (s • x) (algebraMap _ _ c) = s.1 ^ 0 * T.ev x (algebraMap _ _ c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem membership_in_fixed_subring_iff (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (A : Subgroup T.G) (f : T.R) :
    f ∈ m.B V A ↔ (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f := by
  constructor
  · intro hf
    let S : Subring T.R :=
      { carrier := {f | (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f}
        mul_mem' := fun ha hb => ⟨fun g hg => by rw [map_mul, ha.1 g hg, hb.1 g hg], ha.2.mul hb.2⟩
        one_mem' := ⟨fun g _ => map_one _, isIntegral_one⟩
        add_mem' := fun ha hb => ⟨fun g hg => by rw [map_add, ha.1 g hg, hb.1 g hg], ha.2.add hb.2⟩
        zero_mem' := ⟨fun g _ => map_zero _, isIntegral_zero⟩
        neg_mem' := fun ha => ⟨fun g hg => by rw [map_neg, ha.1 g hg], ha.2.neg⟩ }
    exact (Subring.closure_le (t := S)).2 (fun f hf => hf) hf
  · intro hf; exact Subring.subset_closure hf

theorem ext_rho_commutes_with (g : T.G) (f : T.R) : T.ext (T.ρ g).toRingEquiv (T.ι f) = T.ι (T.ρ g f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

end germ_bijection_existence

theorem zero_set_characterization_holds_integral_extension_automorphism : submodule_correspondence_property := by
  intro D C s K T o m ε W ψ l H N main_result_with_hypotheses_padic_matrix_lie_algebra V i hζ a
  classical
  set ev : T.X → T.R →+* ℂ := fun x => (T.ev x).toRingHom with homogeneous_form_eval_diophantine_approximation_main_2
  set Φ : W.F →+* T.Ω := T.φ.comp ψ.toRingHom with mobius_periodicity_diff
  have hΦ : Function.Injective Φ := Φ.injective
  have phi_cont_diff : ∀ b, Φ b = T.φ (ψ b) := fun _ => rfl
  set z := m.z (ε.symm i) with z_def
  have phi_zeta_identity : ∀ l', T.φ (ψ (W.ζ 1 l')) * T.ι T.ν = T.ι (m.z (ε.symm l')) := fun l' => by
    simpa using main_result_with_hypotheses_padic_matrix_lie_algebra.main_bounded_result 1 l'
  have hν : T.ι T.ν ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 T.nu_nonzero_parabolic.1
  have h_root_of_unity_2 : T.φ (ψ (W.ζ 1 i)) ≠ 0 := (map_ne_zero_iff _ hΦ).2 hζ
  have hz : T.ι z ≠ 0 := by rw [z_def, ← phi_zeta_identity i]; exact mul_ne_zero h_root_of_unity_2 hν
  have hfi : ∀ l', T.φ (ψ (W.f i l')) * T.ι z = T.ι (m.z (ε.symm l')) := fun l' => by
    rw [z_def, ← phi_zeta_identity i, ← phi_zeta_identity l', arithmetic_data_bundle_integral_extension_automorphism.f, map_div₀, map_div₀]; field_simp
  have hc : ∀ c : arithmetic_galois_representation_data.algebraic_closure_Q_in_C, T.φ (ψ (algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C W.F c)) = T.ι (algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C T.R c) := main_result_with_hypotheses_padic_matrix_lie_algebra.cs
  have h_z_in_analytic : z ∈ m.A V ⊤ := Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  have h_extra_45 : is_homogeneous_component ev 1 z := m.integer_matrix_one _
  have hermitian_matrix_eq : ∀ c : arithmetic_galois_representation_data.algebraic_closure_Q_in_C, (c : ℂ) ∈ V.toSubring → algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C T.R c ∈ m.A V ⊤ := fun c c_in_span =>
    Subring.subset_closure (Or.inl ⟨c, ⟨c_in_span, by simp⟩, rfl⟩)
  have h1f : ∀ b ∈ W.Z V.toSubring i, ∃ j, ∃ f ∈ m.A V ⊤, is_homogeneous_component ev j f ∧ Φ b * algebraMap T.R T.Ω z ^ j =
      algebraMap T.R T.Ω f := fun b hb =>
    (Z_O_i_le_S (S := integral_closure_subring_integral_extension_automorphism_3 ev Φ (m.A V ⊤) z h_z_in_analytic h_extra_45)
      (integral_closure_le_of_mem fun c c_in_span => ⟨0, algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C T.R c, hermitian_matrix_eq c c_in_span, algebra_map_has_degree_zero c, by rw [pow_zero, mul_one]; exact hc c⟩)
      (fun l' => ⟨1, m.z (ε.symm l'), Subring.subset_closure (Or.inr ⟨_, rfl⟩), m.integer_matrix_one _, by rw [pow_one]; exact hfi l'⟩)) hb
  have hgen : ∀ x ∈ (T.ring_hom_agreement_on_vanishing_elements V ⊤ : Set T.R) ∪ Set.range m.z, ∃ d, x ∈ graded_piece_add_subgroup ev Φ (W.Z V.toSubring i) z d := by
    rintro x (⟨c, c_in_span, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨0, algebra_map_has_degree_zero c, algebraMap arithmetic_galois_representation_data.algebraic_closure_Q_in_C W.F c, le_sup_left (a := ring_hom_agreement_on_vanishing_elements W.F V.toSubring) (coeq_mem_span c_in_span.1),
        by rw [pow_zero, mul_one]; exact hc c⟩
    · refine ⟨1, m.integer_matrix_one k, W.f i (ε k), f_i_l_in_Z_O_i _, ?_⟩
      rw [pow_one]; have := hfi (ε k); rwa [Equiv.symm_apply_apply] at this
  have h_frobenius_defect_eq : ∀ f ∈ m.A V ⊤, ∃ b : ℕ →₀ T.R, (∀ d, is_homogeneous_component ev d (b d) ∧ ∃ w ∈ W.Z V.toSubring i,
      Φ w * algebraMap T.R T.Ω z ^ d = algebraMap T.R T.Ω (b d)) ∧ (b.sum fun _ v => v) = f := fun f hf => by
    obtain ⟨b, hb, hbs⟩ := subring_closure_graded_decomposition (graded_piece_add_subgroup ev Φ (W.Z V.toSubring i) z) graded_piece_mul_closure one_in_zero_graded_piece hgen hf
    exact ⟨b, hb, hbs⟩
  have c1 := integral_closure_membership_iff_integral_extension_automorphism (A := m.A V ⊤) evaluation_faithful_integral_extension_automorphism hΦ hz h1f h_frobenius_defect_eq
  have hr : ∀ b, ∃ j f g, is_homogeneous_component ev j f ∧ is_homogeneous_component ev j g ∧ Φ b = algebraMap T.R T.Ω f / algebraMap T.R T.Ω g := fun b =>
    (T.range_characterization_of_embedding (T.φ (ψ b))).1 (RingHom.mem_range.2 ⟨ψ b, rfl⟩)
  have c2 : ∀ b, b ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ T.φ (ψ b) * T.ι z ^ j = T.ι f := by
    intro b
    constructor
    · intro hb
      obtain ⟨j, f, hfi', hfd, hfe⟩ := integral_element_lift_integral_extension_automorphism evaluation_faithful_integral_extension_automorphism graded_decomposition_exists hz h_z_in_analytic h_extra_45 hr h1f hb
      exact ⟨j, f, (membership_in_fixed_subring_iff m V ⊥ f).2 ⟨fun g hg => by rw [Subgroup.mem_bot.1 hg, map_one]; rfl, hfi'⟩, hfd, hfe⟩
    · rintro ⟨j, f, hfB, hfd, hfe⟩
      exact integral_from_scaled_ring_element evaluation_faithful_integral_extension_automorphism hΦ hz h_frobenius_defect_eq ((membership_in_fixed_subring_iff m V ⊥ f).1 hfB).2 hfd hfe
  refine ⟨c1 a, c2 a, fun M A hM hA => ?_⟩
  have h_rho_fixes_z : ∀ g ∈ A, T.ρ g z = z := fun g hg => by
    obtain ⟨γ, hγ, h_gamma_remainder⟩ := hA g |>.1 hg
    have h_unit_graph_eq_gamma : g ∈ m.Γ := (main_result_with_hypotheses_padic_matrix_lie_algebra.is.1.tag_of g).2 ⟨γ, set_antitone_in_M hM.2 hγ, h_gamma_remainder⟩
    exact (m.full z).2 (Algebra.subset_adjoin ⟨_, rfl⟩) g h_unit_graph_eq_gamma
  rw [arithmetic_data_bundle_integral_extension_automorphism.B, Subring.mem_inf, invariant_characterization, mem_integral_closure_iff_is_integral_valuation_subring_equivalence]
  constructor
  · rintro ⟨h_fderiv_dot, hIc⟩
    obtain ⟨j, f, hfB, hfd, hfe⟩ := (c2 a).1 hIc
    refine ⟨j, f, (membership_in_fixed_subring_iff m V A f).2 ⟨fun g hg => ?_, ((membership_in_fixed_subring_iff m V ⊥ f).1 hfB).2⟩, hfd, hfe⟩
    obtain ⟨γ, hγ, h_gamma_remainder⟩ := (hA g⁻¹).1 (inv_mem hg)
    rw [one_mul, mul_one] at h_gamma_remainder
    have h1 : W.π (o.mat g⁻¹) a = a := by rw [h_gamma_remainder]; exact h_fderiv_dot γ hγ
    have h2 := main_result_with_hypotheses_padic_matrix_lie_algebra.pi g⁻¹ a
    rw [h1, inv_inv] at h2
    apply IsFractionRing.injective T.R T.Ω
    calc T.ι (T.ρ g f) = T.ext (T.ρ g).toRingEquiv (T.ι f) := (ext_rho_commutes_with g f).symm
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [hfe]
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g z) ^ j := by rw [map_mul, map_pow, ext_rho_commutes_with]
      _ = T.φ (ψ a) * T.ι z ^ j := by rw [← h2, h_rho_fixes_z g hg]
      _ = T.ι f := hfe
  · rintro ⟨j, f, hfB, hfd, hfe⟩
    obtain ⟨hfix, hfi'⟩ := (membership_in_fixed_subring_iff m V A f).1 hfB
    refine ⟨fun γ hγ => ?_, integral_from_scaled_ring_element evaluation_faithful_integral_extension_automorphism hΦ hz h_frobenius_defect_eq hfi' hfd hfe⟩
    obtain ⟨g, hg⟩ := (o.inj.2 (map_int_to_rat γ.1)).2 ⟨1, unit_for hγ⟩
    have hgA : g ∈ A := (hA g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩
    have h2 := main_result_with_hypotheses_padic_matrix_lie_algebra.pi g a
    rw [← hg]
    apply hΦ
    rw [phi_cont_diff, phi_cont_diff, h2]
    apply mul_right_cancel₀ (pow_ne_zero j hz)
    calc T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι z ^ j
        = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g⁻¹ z) ^ j := by rw [h_rho_fixes_z g⁻¹ (inv_mem hgA)]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [map_mul, map_pow, ext_rho_commutes_with]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.ι f) := by rw [hfe]
      _ = T.ι (T.ρ g⁻¹ f) := ext_rho_commutes_with _ _
      _ = T.ι f := by rw [hfix g⁻¹ (inv_mem hgA)]
      _ = T.φ (ψ a) * T.ι z ^ j := hfe.symm


end almost_complex_lattice_automorphic.integral_extension_automorphism
