import Proofs.pade_approx_presentation
import Proofs.teichmuller_power_series_lift
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.p_adic_quotient_completion
open MvPowerSeries filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion
open Ideal (span mem_span_singleton)

variable {p m : ℕ} {R S T R' S' W : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing R'] [CommRing S'] [CommRing W]

variable (p) in
def divisibility_structure (q : R →+* R') : Prop := Function.Surjective q ∧ ∀ x, q x = 0 ↔ (p : R) ∣ x
variable (p R) in
abbrev map_int_poly_to_rat : R →+* R ⧸ project_onto_lie_g p R := Ideal.Quotient.mk _
theorem quotient_mk_satisfies_condition : divisibility_structure p (map_int_poly_to_rat p R) := ⟨Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton⟩
theorem divisibility_structure.box_eqv {q : R →+* R'} (h : divisibility_structure p q) : ∃ e : (R ⧸ project_onto_lie_g p R) ≃+* R', ∀ x, e (map_int_poly_to_rat p R x) = q x :=
  ⟨(Ideal.quotEquivOfEq (Ideal.ext fun x => mem_span_singleton.trans (h.2 x).symm)).trans
    (RingHom.quotientKerEquivOfSurjective h.1), fun _ => rfl⟩
theorem divisibility_structure.eq {q : R →+* R'} (h : divisibility_structure p q) {a b : R} : q a = q b ↔ (p : R) ∣ a - b := by rw [← h.2, map_sub, sub_eq_zero]
theorem divisibility_structure.integrable_zero_2 {q : R →+* R'} (h : divisibility_structure p q) : (p : R') = 0 := by rw [← map_natCast q, h.2]
theorem divisibility_structure.bounded_factorial_instance {q : R →+* R'} (h : divisibility_structure p q) (g : R →+* T) (h0 : (p : T) = 0) : ∃ g' : R' →+* T, g'.comp q = g :=
  ⟨_, q.liftOfSurjective_comp h.1 ⟨g, fun x hx => by
    obtain ⟨y, rfl⟩ := (h.2 x).1 hx
    rw [RingHom.mem_ker, map_mul, map_natCast, h0, zero_mul]⟩⟩
theorem divisibility_structure.final_property {q : R →+* R'} (h : divisibility_structure p q) : divisibility_structure p (MvPowerSeries.map (σ := Fin m) q) := by
  refine ⟨fun f => ?_, fun f => by simp only [divisibility_by_prime_coeffwise, MvPowerSeries.ext_iff, coeff_map, map_zero, h.2]⟩
  choose u hu using fun d => h.1 (coeff d f)
  obtain ⟨g, hg⟩ := mv_power_series_coefficient_surjection u
  exact ⟨g, MvPowerSeries.ext fun d => by rw [coeff_map, hg, hu]⟩
theorem divisibility_structure.to_mvpolynomial {σ : Type} {q : R →+* R'} (h : divisibility_structure p q) : divisibility_structure p (MvPolynomial.map (σ := σ) q) :=
  ⟨MvPolynomial.map_surjective q h.1, fun f => by
    simp only [← map_natCast (MvPolynomial.C : R →+* MvPolynomial σ R), MvPolynomial.C_dvd_iff_dvd_coeff, MvPolynomial.ext_iff,
      MvPolynomial.coeff_map, ← h.2]
    rfl⟩
theorem etale_iff_lift_through_p_adic_completion {q : R →+* R'} {q' : S →+* S'} (h : divisibility_structure p q) (h' : divisibility_structure p q') {η : R →+* S} :
    induces_etale_map_mod_p p η ↔ ∃ f : R' →+* S', f.Etale ∧ f.comp q = q'.comp η := by
  obtain ⟨e, he⟩ := h.box_eqv
  obtain ⟨e', coroot_commutes_with_other_e⟩ := h'.box_eqv
  have c := @RingHom.Etale.stableUnderComposition
  constructor <;> rintro ⟨f, a, b⟩
  · refine ⟨_, c _ e'.toRingHom (c e.symm.toRingHom f (.of_bijective e.symm.bijective) a) (.of_bijective e'.bijective),
      RingHom.ext fun x => ?_⟩
    show e' (f (e.symm (q x))) = q' (η x)
    rw [← he, e.symm_apply_apply, ← coroot_commutes_with_other_e]; exact congrArg e' (RingHom.congr_fun b x)
  · refine ⟨_, c _ e'.symm.toRingHom (c e.toRingHom f (.of_bijective e.bijective) a) (.of_bijective e'.symm.bijective),
      RingHom.ext fun x => ?_⟩
    show e'.symm (f (e (map_int_poly_to_rat p R x))) = map_int_poly_to_rat p S (η x)
    rw [he, RingEquiv.symm_apply_eq, coroot_commutes_with_other_e]; exact RingHom.congr_fun b x
theorem p_etale_comp {η : R →+* S} {ζ : S →+* T} (a : induces_etale_map_mod_p p η) (b : induces_etale_map_mod_p p ζ) : induces_etale_map_mod_p p (ζ.comp η) :=
  let ⟨f, a, a'⟩ := a
  let ⟨g, b, b'⟩ := b
  ⟨g.comp f, RingHom.Etale.stableUnderComposition f g a b, by rw [RingHom.comp_assoc, a', ← RingHom.comp_assoc, b']; rfl⟩
theorem p_adic_hensellifting (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) {η : R →+* S} (a : p_adic_complete_regular p S) (b : induces_etale_map_mod_p p η) (c : IsAdicComplete (project_onto_lie_g p T) T) {ρ : T →+* R'}
    (h : divisibility_structure p ρ) (x : R →+* T) (y : S →+* R') (e : y.comp η = ρ.comp x) : ∃ y' : S →+* T, ρ.comp y' = y ∧ y'.comp η = x := by
  obtain ⟨u, hu⟩ := h.box_eqv
  obtain ⟨y', ⟨h1, h2⟩, -⟩ := el p R S T η hp a b _ c (Ideal.mem_span_singleton_self _) x (u.symm.toRingHom.comp y)
    (RingHom.ext fun r => u.symm_apply_eq.2 ((RingHom.congr_fun e r).trans (hu _).symm))
  exact ⟨y', RingHom.ext fun s => (hu _).symm.trans (u.eq_symm_apply.1 (RingHom.congr_fun h1 s)), h2⟩

theorem mem_p_adic_ideal_iff_dvd {k : ℕ} {x : R} : x ∈ project_onto_lie_g p R ^ k ↔ (p : R) ^ k ∣ x := by rw [Ideal.span_singleton_pow, mem_span_singleton]
theorem is_adic_complete_of_two_conditions {I : Ideal R} (h1 : ∀ x, (∀ k, x ∈ I ^ k) → x = 0)
    (h2 : ∀ f : ℕ → R, (∀ {m n}, m ≤ n → f m - f n ∈ I ^ m) → ∃ L, ∀ n, f n - L ∈ I ^ n) : IsAdicComplete I R where
  haus' x hx := h1 x (by simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx)
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hf ⊢
    exact h2 f hf
theorem is_adic_complete_of_nilpotent_p {i : ℕ} (h : (p : R) ^ i = 0) : IsAdicComplete (project_onto_lie_g p R) R :=
  is_adic_complete_of_two_conditions (fun x hx => by simpa [mem_p_adic_ideal_iff_dvd, h] using hx i) fun f hf => ⟨f i, fun n => by
    rcases le_total n i with e | e
    · exact hf e
    · have := hf e
      rw [mem_p_adic_ideal_iff_dvd, h, zero_dvd_iff, sub_eq_zero] at this
      simp [this]⟩
theorem is_unit_mod_p_adic (h : IsAdicComplete (project_onto_lie_g p R) R) {x y : R} (u : IsUnit x) (d : (p : R) ∣ x - y) : IsUnit y := by
  obtain ⟨v, boolean_component_weight⟩ := u.exists_right_inv
  have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (project_onto_lie_g p R) (mem_span_singleton.2 d)) (-v)
  exact isUnit_of_mul_isUnit_left (y := v) (by convert this using 1; linear_combination boolean_component_weight)
theorem exists_pi_factorization {π : R} {x : R} (h : ∃ n, ¬ π ^ n ∣ x) : ∃ a y, x = π ^ a * y ∧ ¬ π ∣ y := by
  obtain ⟨a, h1, h2⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => ¬ π ^ n ∣ x) (by simp) h
  obtain ⟨y, rfl⟩ := not_not.1 h1
  exact ⟨a, y, rfl, fun e => h2 (by rw [pow_succ]; exact mul_dvd_mul_left _ e)⟩
theorem valuation_descent (h : p_adic_complete_regular p R) {x : R} (x0 : x ≠ 0) : ∃ n, ¬ (p : R) ^ n ∣ x :=
  not_forall.1 fun e => x0 (krull_intersection_zero h.2 fun k => mem_p_adic_ideal_iff_dvd.2 (e k))
theorem p_prime_ideal_mul_not_dvd (d : (project_onto_lie_g p R).IsPrime) {a b : R} (ha : ¬ (p : R) ∣ a) (hb : ¬ (p : R) ∣ b) : ¬ (p : R) ∣ a * b := fun e =>
  (d.mem_or_mem (mem_span_singleton.2 e)).elim (fun h => ha (mem_span_singleton.1 h)) fun h => hb (mem_span_singleton.1 h)
theorem p_prime_ideal_one_not_dvd (d : (project_onto_lie_g p R).IsPrime) : ¬ (p : R) ∣ 1 := fun e => d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 e))
theorem affine_set (h : p_adic_complete_regular p R) (d : (project_onto_lie_g p R).IsPrime) : IsDomain R := by
  haveI : Nontrivial R := nontrivial_of_ne 1 0 fun e => p_prime_ideal_one_not_dvd d (e ▸ dvd_zero _)
  haveI : NoZeroDivisors R := ⟨fun {a b} e => by
    by_contra! z
    obtain ⟨i, a, rfl, ha⟩ := exists_pi_factorization (valuation_descent h z.1)
    obtain ⟨j, b, rfl, hb⟩ := exists_pi_factorization (valuation_descent h z.2)
    rw [mul_mul_mul_comm, ← pow_add, (h.1.pow _).left.mul_left_eq_zero_iff] at e
    exact p_prime_ideal_mul_not_dvd d ha hb (e ▸ dvd_zero _)⟩
  exact NoZeroDivisors.to_isDomain R
theorem p_etale_reflects_divisibility {β : R →+* S} (s : truncation_cone_approximation p β) (r : IsRegular (p : S)) (k : ℕ) {a : R} (h : (p : S) ^ k ∣ β a) : (p : R) ^ k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, rfl⟩ := s a ((dvd_pow_self _ k.succ_ne_zero).trans h)
    rw [map_mul, map_natCast, pow_succ', r.left.dvd_cancel_left] at h
    rw [pow_succ']; exact mul_dvd_mul_left _ (ih h)
theorem lift_zmod_equidistribution_approximation (w : growth_condition_siegel_parabolic_covering p W) : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (q : W →+* k), divisibility_structure p q := by
  haveI := w.2.2.1
  letI := Ideal.Quotient.field (project_onto_lie_g p W)
  refine ⟨W ⧸ project_onto_lie_g p W, inferInstance, .of_exists_root _ fun f hf i => ?_, (CharP.charP_iff_prime_eq_zero w.1).2 quotient_mk_satisfies_condition.integrable_zero_2, _, quotient_mk_satisfies_condition⟩
  obtain ⟨g, rfl, e, hg⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (map_int_poly_to_rat p W) Ideal.Quotient.mk_surjective f) hf
  obtain ⟨a, ha⟩ := w.2.2.2 g hg (e ▸ Polynomial.degree_pos_of_irreducible i)
  exact ⟨map_int_poly_to_rat p W a, by rw [Polynomial.eval_map, Polynomial.eval₂_hom, quotient_mk_satisfies_condition.2]; exact ha⟩
theorem not_dvd_implies_unit (w : growth_condition_siegel_parabolic_covering p W) {a : W} (h : ¬ (p : W) ∣ a) : IsUnit a := by
  obtain ⟨b, c, hc, e⟩ := w.2.2.1.exists_inv (mt mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (is_unit_mod_p_adic w.2.1.2 isUnit_one (by rw [← e, add_sub_cancel_left]; exact mem_span_singleton.1 hc))

def ext (U : presentation_data_pade_approximation_main p W m) (i : U.S →+* T) (a : p_adic_complete_regular p T) (b : induces_etale_map_mod_p p i) : presentation_data_pade_approximation_main p W m :=
  ⟨T, i.comp U.j, fun l => i (U.t l), a, by rw [← MvPolynomial.comp_eval₂Hom]; exact p_etale_comp U.etale_and_subring b⟩
def iInf_mem_x {ι : Type} [Finite ι] (V : ι → presentation_data_pade_approximation_main p W m) : presentation_data_pade_approximation_main p W m := ⟨∀ i, (V i).S, RingHom.pi fun i => (V i).j, fun l i => (V i).t l,
  ⟨(Commute.isRegular_iff (Commute.all _)).2 fun _ _ e => funext fun i => (V i).pad.1.left (congrFun e i),
    is_adic_complete_of_two_conditions (fun x hx => funext fun i => krull_intersection_zero (V i).pad.2 fun k => mem_p_adic_ideal_iff_dvd.2 (pi_dvd_iff.1 (mem_p_adic_ideal_iff_dvd.1 (hx k)) i)) fun f hf => by
      choose L hL using fun i => prec' (V i).pad.2 (fun n => f n i) fun e => mem_p_adic_ideal_iff_dvd.2 (pi_dvd_iff.1 (mem_p_adic_ideal_iff_dvd.1 (hf e)) i)
      exact ⟨L, fun n => mem_p_adic_ideal_iff_dvd.2 (pi_dvd_iff.2 fun i => mem_p_adic_ideal_iff_dvd.1 (hL i n))⟩⟩, by
  choose f a b using fun i => (V i).etale_and_subring
  refine (etale_iff_lift_through_p_adic_completion quotient_mk_satisfies_condition (q' := RingHom.pi fun i => (map_int_poly_to_rat p (V i).S).comp (Pi.evalRingHom _ i)) ⟨fun x => ?_, fun x => ?_⟩).2
    ⟨RingHom.pi f, ?_, RingHom.ext fun x => funext fun i => (RingHom.congr_fun (b i) x).trans (congrArg (map_int_poly_to_rat p _) ?_)⟩
  · choose y hy using fun i => Ideal.Quotient.mk_surjective (x i)
    exact ⟨y, funext hy⟩
  · exact funext_iff.trans ((forall_congr' fun i => quotient_mk_satisfies_condition.2 (x i)).trans pi_dvd_iff.symm)
  · letI := fun i => (f i).toAlgebra
    haveI := fun i => (a i).toAlgebra
    exact RingHom.etale_algebraMap.2 (inferInstance : Algebra.Etale (MvPolynomial (Fin m) W ⧸ project_onto_lie_g p _) (∀ i, (V i).S ⧸ project_onto_lie_g p _))
  · exact (MvPolynomial.map_eval₂Hom (RingHom.pi fun i => (V i).j) (fun l i => (V i).t l) (Pi.evalRingHom (fun i => (V i).S) i) x).symm⟩
theorem composition_of_morphism {U V V' : presentation_data_pade_approximation_main p W m} {π π'} (a : parabolic_automorphism_structure U V π) (b : parabolic_automorphism_structure V V' π') : parabolic_automorphism_structure U V' (π'.comp π) :=
  ⟨by rw [RingHom.comp_assoc, a.1, b.1], fun i => by rw [RingHom.comp_apply, a.2, b.2]⟩

end almost_complex_lattice_automorphic.pade_approximation_main.p_adic_quotient_completion
