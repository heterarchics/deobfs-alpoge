module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
variable {A : Type} [CommRing A]

abbrev integer_monoid_algebra (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def single_element (t : A) : integer_monoid_algebra A := MonoidAlgebra.single t 1
def additivity_defect (s t : A) : integer_monoid_algebra A := single_element s + single_element t - single_element (s + t)
def witt_ideal (A : Type) [CommRing A] : Ideal (integer_monoid_algebra A) := Ideal.span {x | ∃ s t, x = additivity_defect s t}
def scaled_width_nnreal (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : integer_monoid_algebra A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem teichmuller_map_mul (s t : A) : single_element (s * t) = single_element s * single_element t := by
  simp [single_element, MonoidAlgebra.single_mul_single]

theorem teichmuller_map_one : single_element (1 : A) = 1 := rfl

theorem teichmuller_map_pow (t : A) (k : ℕ) : single_element (t ^ k) = single_element t ^ k := by
  simp [single_element, MonoidAlgebra.single_pow]

theorem teichmuller_bracket_mul_left (r s t : A) : single_element r * additivity_defect s t = additivity_defect (r * s) (r * t) := by
  simp only [additivity_defect, ← mul_add, teichmuller_map_mul, mul_sub]

theorem witt_bracket_in_ideal (s t : A) : additivity_defect s t ∈ witt_ideal A := Ideal.subset_span ⟨s, t, rfl⟩

theorem teichmuller_verschiebung_compose (p : ℕ) [Fact p.Prime] (t : A) : scaled_width_nnreal p A (single_element t) = WittVector.teichmuller p t := by
  simp [scaled_width_nnreal, single_element]

private theorem add_subgroup_eq_by_teichmuller (H : AddSubgroup (integer_monoid_algebra A)) (h : ∀ t, single_element t ∈ H) (χ : integer_monoid_algebra A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem ideal_in_closure_of_brackets {χ : integer_monoid_algebra A} (h : χ ∈ witt_ideal A) :
    χ ∈ AddSubgroup.closure {x : integer_monoid_algebra A | ∃ s t, x = additivity_defect s t} := by
  set H := AddSubgroup.closure {x : integer_monoid_algebra A | ∃ s t, x = additivity_defect s t}
  have commutator_in_r (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (single_element r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, teichmuller_bracket_mul_left r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact add_subgroup_eq_by_teichmuller (H.comap (AddMonoidHom.mulRight x)) (fun r => commutator_in_r r hx) a

private def ev (A : Type) [CommRing A] : integer_monoid_algebra A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem ev_teichmuller (t : A) : ev A (single_element t) = t := by simp [ev, single_element]

private def quotient_map_module_map_teichmuller (A : Type) [CommRing A] : A →+ integer_monoid_algebra A ⧸ witt_ideal A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (single_element t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact witt_bracket_in_ideal s t

private theorem ev_zero_implies_in_ideal {χ : integer_monoid_algebra A} (h : ev A χ = 0) : χ ∈ witt_ideal A := by
  have key : Ideal.Quotient.mk (witt_ideal A) χ = quotient_map_module_map_teichmuller A (ev A χ) := by
    refine add_subgroup_eq_by_teichmuller (AddMonoidHom.eqLocus (Ideal.Quotient.mk (witt_ideal A) : integer_monoid_algebra A →+ integer_monoid_algebra A ⧸ witt_ideal A)
      ((quotient_map_module_map_teichmuller A).comp (ev A : integer_monoid_algebra A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (witt_ideal A) (single_element t) = quotient_map_module_map_teichmuller A (ev A (single_element t))
    rw [ev_teichmuller]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem witt_bracket_cocycle_identity (s t b : A) : additivity_defect s t = additivity_defect s b + additivity_defect (s + b) t - additivity_defect (s + t) b := by
  simp only [additivity_defect, add_right_comm s b t]
  abel

private theorem ideal_in_closure_nonzero_brackets {ι K : Type} [Field K] [Infinite K] {χ : integer_monoid_algebra (ι → K)} (h : χ ∈ witt_ideal (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = additivity_defect s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (ideal_in_closure_of_brackets h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [witt_bracket_cocycle_identity s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem ideal_power_in_closure_products {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : integer_monoid_algebra (ι → K)} (h : χ ∈ witt_ideal (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, additivity_defect (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (ideal_in_closure_nonzero_brackets (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, additivity_defect (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (ideal_in_closure_nonzero_brackets hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (additivity_defect s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem prime_in_ideal : (p : integer_monoid_algebra A) ∈ witt_ideal A :=
  ev_zero_implies_in_ideal (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_sq_le_self_mul_sq_sup_span : witt_ideal A ≤ witt_ideal A * witt_ideal A ⊔ Ideal.span {(p : integer_monoid_algebra A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (single_element a) (single_element b)
  obtain ⟨v, boolean_component_weight⟩ := exists_add_pow_prime_eq hp (additivity_defect a b) (single_element (a + b))
  have hsum : additivity_defect a b + single_element (a + b) = single_element a + single_element b := by rw [additivity_defect, sub_add_cancel]
  have key : additivity_defect (frobenius A p a) (frobenius A p b) =
      additivity_defect a b ^ p + p * (additivity_defect a b * single_element (a + b) * v - single_element a * single_element b * u) := by
    rw [additivity_defect, ← map_add]
    simp only [frobenius_def, teichmuller_map_pow]
    rw [hsum] at boolean_component_weight
    linear_combination boolean_component_weight - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (witt_bracket_in_ideal a b) p)

private theorem ideal_le_self_pow_sup_span (n : ℕ) : witt_ideal A ≤ witt_ideal A ^ n ⊔ Ideal.span {(p : integer_monoid_algebra A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_sq_le_self_mul_sq_sup_span p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem verschieb_coeff_zero_eq_evaluate (χ : integer_monoid_algebra A) : (scaled_width_nnreal p A χ).coeff 0 = ev A χ := by
  refine add_subgroup_eq_by_teichmuller (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (scaled_width_nnreal p A : integer_monoid_algebra A →+ WittVector p A))
    (ev A : integer_monoid_algebra A →+ A)) (fun t => ?_) χ
  change (scaled_width_nnreal p A (single_element t)).coeff 0 = ev A (single_element t)
  rw [teichmuller_verschiebung_compose, ev_teichmuller, WittVector.teichmuller_coeff_zero]

private theorem mem_ideal_pow_implies_p_pow_divides_verschiebung {n : ℕ} {χ : integer_monoid_algebra A} (h : χ ∈ witt_ideal A ^ n) :
    (p : WittVector p A) ^ n ∣ scaled_width_nnreal p A χ := by
  have h₁ : (witt_ideal A).map (scaled_width_nnreal p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, verschieb_coeff_zero_eq_evaluate]
    simp [additivity_defect, ev_teichmuller]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem p_pow_divides_verschiebung_implies_mem_ideal_pow {n : ℕ} {χ : integer_monoid_algebra A} (h : (p : WittVector p A) ^ n ∣ scaled_width_nnreal p A χ) :
    χ ∈ witt_ideal A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ witt_ideal A := by
      refine ev_zero_implies_in_ideal ?_
      rw [← verschieb_coeff_zero_eq_evaluate p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_self_pow_sup_span p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (mem_ideal_pow_implies_p_pow_divides_verschiebung p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : scaled_width_nnreal p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (prime_in_ideal p)

private theorem p_pow_divides_iff_coeffs_vanish (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem teichmuller_neg_one_eq_neg_one_module_map_teichmuller_2 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, p_pow_divides_iff_coeffs_vanish,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem teichmuller_sum_coeff_formula {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def ghost_component_correction_def (n : ℕ) (h : ℤ) (ξ : WittVector p A) : integer_monoid_algebra A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (single_element (ξ.coeff j ^ p ^ (n - 1 - j)) - single_element (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem ghost_component_correction_coeff (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (scaled_width_nnreal p A (ghost_component_correction_def n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have complex_sign_to_zmod2 : scaled_width_nnreal p A (ghost_component_correction_def n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [ghost_component_correction_def, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, teichmuller_verschiebung_compose, teichmuller_verschiebung_compose, ← neg_one_mul, map_mul, teichmuller_neg_one_eq_neg_one_module_map_teichmuller_2 hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ scaled_width_nnreal p A (ghost_component_correction_def n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [complex_sign_to_zmod2, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [p_pow_divides_iff_coeffs_vanish, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, teichmuller_sum_coeff_formula τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem correction_approximates_frobenius_mod_p_pow (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    scaled_width_nnreal p A (ghost_component_correction_def n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [p_pow_divides_iff_coeffs_vanish, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [ghost_component_correction_coeff hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem correction_additive_mod_ideal_pow (ξ ε : WittVector p A) : ghost_component_correction_def n h (ξ + ε) - (ghost_component_correction_def n h ξ + ghost_component_correction_def n h ε) ∈ witt_ideal A ^ n := by
  refine p_pow_divides_verschiebung_implies_mem_ideal_pow p ?_
  have hsum := (correction_approximates_frobenius_mod_p_pow hp hh (ξ + ε)).sub
    ((correction_approximates_frobenius_mod_p_pow hp hh ξ).add (correction_approximates_frobenius_mod_p_pow hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem correction_on_integers_mod_ideal_pow (z : ℤ) : ghost_component_correction_def n h (z : WittVector p A) - z • single_element 1 ∈ witt_ideal A ^ n := by
  refine p_pow_divides_verschiebung_implies_mem_ideal_pow p ?_
  have hz := correction_approximates_frobenius_mod_p_pow hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, teichmuller_map_one, map_one, zsmul_one]

end entropy_decomposition_determinant.module_map_teichmuller
