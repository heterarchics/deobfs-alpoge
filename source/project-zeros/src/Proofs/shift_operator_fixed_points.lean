import Mathlib
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

private theorem end_mul_apply {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

private theorem end_sub_apply {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f - g) x = f x - g x := rfl

private theorem end_finset_sum_apply {M : Type*} [AddCommGroup M] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  AddMonoidHom.finsetSum_apply f s x

private theorem shift_eq_taylor_coe {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (f : Fin d → B) (i : Fin d) :
    shift_end_with_twist τ d f i = if h : i.val + 1 < d then f ⟨i.val + 1, h⟩ else τ (f ⟨0, Fin.pos i⟩) := rfl

private theorem shift_operator_power_apply {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (r : ℕ) (g : Fin d → B) (i : Fin d) (h : i.val + r < d),
      ((shift_end_with_twist τ d) ^ r) g i = g ⟨i.val + r, h⟩ := by
  intro r
  induction r with
  | zero =>
    intro g i h
    rw [pow_zero, AddMonoid.End.one_apply]
    rfl
  | succ r ih =>
    intro g i h
    rw [pow_succ, end_mul_apply, ih _ i (by omega), shift_eq_taylor_coe,
      dif_pos (by (try simp only [Fin.val_mk]); omega)]
    exact congrArg g (Fin.ext (by (try simp only [Fin.val_mk]); omega))

private theorem fixed_point_iterates_shift_operator_exact_sequences {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (f : M)
    (hf : σ f = f) : ∀ j : ℕ, (σ ^ j) f = f := by
  intro j
  induction j with
  | zero => rw [pow_zero, AddMonoid.End.one_apply]
  | succ j ih => rw [pow_succ, end_mul_apply, hf, ih]

private theorem shift_operator_d_power_apply {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (g : Fin d → B) (i : Fin d) : ((shift_end_with_twist τ d) ^ d) g i = τ (g i) := by
  have hi := i.isLt
  rw [show (shift_end_with_twist τ d) ^ d = shift_end_with_twist τ d ^ (d - 1 - i.val) * shift_end_with_twist τ d * shift_end_with_twist τ d ^ i.val by
    rw [← pow_succ, ← pow_add]; congr 1; omega]
  rw [end_mul_apply, end_mul_apply, shift_operator_power_apply τ d _ _ i (by omega), shift_eq_taylor_coe,
    dif_neg (by (try simp only [Fin.val_mk]); omega),
    shift_operator_power_apply τ d _ g ⟨0, by omega⟩ (by (try simp only [Fin.val_mk]); omega)]
  exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))

private theorem shift_fixed_implies_constant {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) (f : Fin d → B) (hf : shift_end_with_twist τ d f = f) :
    (∀ i, f i = f ⟨0, hd⟩) ∧ τ (f ⟨0, hd⟩) = f ⟨0, hd⟩ := by
  have hp := fixed_point_iterates_shift_operator_exact_sequences (shift_end_with_twist τ d) f hf
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := shift_operator_power_apply τ d i.val f ⟨0, hd⟩ (by simp)
    rw [hp] at h1
    rw [h1]
    exact congrArg f (Fin.ext (by simp))
  · have h2 := shift_operator_d_power_apply τ d f ⟨0, hd⟩
    rw [hp] at h2
    exact h2.symm

private theorem shift_d_power_iterate {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ) :
    ∀ (q : ℕ) (g : Fin d → B) (i : Fin d),
      (((shift_end_with_twist τ d) ^ d) ^ q) g i = (τ ^ q) (g i) := by
  intro q
  induction q with
  | zero =>
    intro g i
    rw [pow_zero, pow_zero]
    rfl
  | succ q ih =>
    intro g i
    rw [pow_succ, pow_succ, end_mul_apply, end_mul_apply, ih, shift_operator_d_power_apply]

private theorem shift_order_divides_de {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hτ : τ ^ e = 1) : shift_end_with_twist τ d ^ (d * e) = 1 := by
  refine DFunLike.ext _ _ fun f => funext fun i => ?_
  rw [pow_mul, shift_d_power_iterate, hτ]
  rfl

private theorem norm_sum_factorization {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (d : ℕ) :
    ∀ e : ℕ, sum_of_iterated_endomorphism σ (d * e) =
      (∑ q ∈ Finset.range e, (σ ^ d) ^ q) * ∑ r ∈ Finset.range d, σ ^ r := by
  intro e
  induction e with
  | zero => simp [sum_of_iterated_endomorphism]
  | succ e ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    unfold sum_of_iterated_endomorphism
    rw [show d * (e + 1) = d * e + d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add, pow_mul]

private theorem norm_map_fixed_point {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (n : ℕ)
    (h : σ ^ n = 1) (f : M) : σ (sum_of_iterated_endomorphism σ n f) = sum_of_iterated_endomorphism σ n f := by
  have h1 := mul_geom_sum σ n
  rw [h, sub_self] at h1
  have h2 : ((σ - 1) * sum_of_iterated_endomorphism σ n) f = 0 := by
    rw [sum_of_iterated_endomorphism, h1]
    rfl
  rw [end_mul_apply, end_sub_apply, AddMonoid.End.one_apply, sub_eq_zero] at h2
  exact h2

private theorem shift_norm_map_constant {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (f : Fin d → B) :
    sum_of_iterated_endomorphism (shift_end_with_twist τ d) (d * e) f = fun _ => sum_of_iterated_endomorphism τ e (∑ j, f j) := by
  have hfix := (shift_fixed_implies_constant τ d hd _ (norm_map_fixed_point _ _ (shift_order_divides_de τ d e hτ) f)).1
  funext i
  rw [hfix i, norm_sum_factorization]
  simp only [sum_of_iterated_endomorphism, end_mul_apply, end_finset_sum_apply, Finset.sum_apply, shift_d_power_iterate]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun x => (τ ^ q) x) ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [shift_operator_power_apply τ d j.val f ⟨0, hd⟩ (by simp)]
  exact congrArg f (Fin.ext (by simp))

private theorem end_ker_mem_iff {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.ker ↔ σ x = 0 := AddMonoidHom.mem_ker

private theorem end_range_mem_iff {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ σ.range ↔ ∃ y, σ y = x := AddMonoidHom.mem_range

private theorem mem_ker_one_minus_sigma_iff_fixed {M : Type*} [AddCommGroup M] (σ : AddMonoid.End M) (x : M) :
    x ∈ (1 - σ).ker ↔ σ x = x := by
  rw [end_ker_mem_iff, end_sub_apply, AddMonoid.End.one_apply, sub_eq_zero, eq_comm]

private theorem constant_range_shift_equiv {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) (b : B) :
    (fun _ => b) ∈ (sum_of_iterated_endomorphism (shift_end_with_twist τ d) (d * e)).range ↔ b ∈ (sum_of_iterated_endomorphism τ e).range := by
  rw [end_range_mem_iff, end_range_mem_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨∑ j, f j, ?_⟩
    have h := congrFun ((shift_norm_map_constant τ d e hd hτ f).symm.trans hf) ⟨0, hd⟩
    exact h
  · rintro ⟨c, hc⟩
    refine ⟨Pi.single ⟨0, hd⟩ c, ?_⟩
    rw [shift_norm_map_constant τ d e hd hτ]
    funext i
    simp [hc]

private noncomputable def ker_one_minus_shift_equiv {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d : ℕ)
    (hd : 0 < d) : (1 - shift_end_with_twist τ d).ker ≃+ (1 - τ).ker where
  toFun f := ⟨f.1 ⟨0, hd⟩, (mem_ker_one_minus_sigma_iff_fixed τ _).2
    (shift_fixed_implies_constant τ d hd f.1 ((mem_ker_one_minus_sigma_iff_fixed _ _).1 f.2)).2⟩
  invFun b := ⟨fun _ => b.1, (mem_ker_one_minus_sigma_iff_fixed _ _).2 (by
    funext i
    rw [shift_eq_taylor_coe]
    split_ifs
    · rfl
    · exact (mem_ker_one_minus_sigma_iff_fixed τ b.1).1 b.2)⟩
  left_inv f := Subtype.ext (funext fun i =>
    ((shift_fixed_implies_constant τ d hd f.1 ((mem_ker_one_minus_sigma_iff_fixed _ _).1 f.2)).1 i).symm)
  right_inv b := rfl
  map_add' f g := rfl

private theorem trunc_shift_factorization {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, shift_end_with_twist τ (m + 1) g j = ∑ j, g j - g 0 + τ (g 0) := by
  have h1 : ∀ i : Fin m, shift_end_with_twist τ (m + 1) g i.castSucc = g i.succ := by
    intro i
    have hi := i.isLt
    rw [shift_eq_taylor_coe, dif_pos (by simp only [Fin.val_castSucc]; omega)]
    exact congrArg g (Fin.ext (by simp))
  have h2 : shift_end_with_twist τ (m + 1) g (Fin.last m) = τ (g 0) := by
    rw [shift_eq_taylor_coe, dif_neg (by simp)]
    exact congrArg (fun x => τ (g x)) (Fin.ext (by simp))
  rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, Fin.sum_univ_succ g]
  abel

private theorem sum_one_minus_shift_eq_one_minus_tau_first {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (g : Fin (m + 1) → B) :
    ∑ j, ((1 - shift_end_with_twist τ (m + 1)) g) j = (1 - τ) (g 0) := by
  simp only [end_sub_apply, AddMonoid.End.one_apply, Pi.sub_apply, Finset.sum_sub_distrib,
    trunc_shift_factorization]
  abel

private theorem telescoping_valuation_bound {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) (hf : ∑ j, f j = 0) : ∃ g, (1 - shift_end_with_twist τ (m + 1)) g = f := by
  let F : ℕ → B := fun k => if h : k < m + 1 then f ⟨k, h⟩ else 0
  refine ⟨fun i => -∑ k ∈ Finset.range i.val, F k, ?_⟩
  funext i
  rw [end_sub_apply, AddMonoid.End.one_apply, Pi.sub_apply, shift_eq_taylor_coe]
  split_ifs with h
  · show -∑ k ∈ Finset.range i.val, F k - -∑ k ∈ Finset.range (i.val + 1), F k = f i
    rw [Finset.sum_range_succ]
    have hF : F i.val = f i := dif_pos i.isLt
    rw [hF]
    abel
  · have hi : i.val = m := by omega
    show -∑ k ∈ Finset.range i.val, F k - τ (-∑ k ∈ Finset.range 0, F k) = f i
    rw [Finset.sum_range_zero, neg_zero, map_zero, sub_zero]
    have hsum : ∑ k ∈ Finset.range (m + 1), F k = ∑ j, f j := by
      rw [Finset.sum_range]
      exact Finset.sum_congr rfl fun j _ => dif_pos j.isLt
    rw [hf, Finset.sum_range_succ] at hsum
    have h_measurable_5 : F m = f i := by
      show (if h : m < m + 1 then f ⟨m, h⟩ else 0) = f i
      rw [dif_pos (Nat.lt_succ_self m)]
      exact congrArg f (Fin.ext hi.symm)
    rw [hi, ← h_measurable_5, neg_eq_iff_add_eq_zero]
    exact hsum

private theorem mem_range_one_minus_shift_iff_sum {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m : ℕ)
    (f : Fin (m + 1) → B) :
    f ∈ (1 - shift_end_with_twist τ (m + 1)).range ↔ ∑ j, f j ∈ (1 - τ).range := by
  rw [end_range_mem_iff, end_range_mem_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, (sum_one_minus_shift_eq_one_minus_tau_first τ m g).symm⟩
  · rintro ⟨b, hb⟩
    have hs0 : ∑ j, (f - (1 - shift_end_with_twist τ (m + 1)) (Pi.single 0 b)) j = 0 := by
      simp only [Pi.sub_apply]
      rw [Finset.sum_sub_distrib, sum_one_minus_shift_eq_one_minus_tau_first, ← hb, Pi.single_eq_same, sub_self]
    obtain ⟨g, hg⟩ := telescoping_valuation_bound τ m _ hs0
    refine ⟨g + Pi.single 0 b, ?_⟩
    rw [map_add, hg, sub_add_cancel]

private def sum_ker_shift_to_ker_tau {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (m e : ℕ)
    (hτ : τ ^ e = 1) :
    (sum_of_iterated_endomorphism (shift_end_with_twist τ (m + 1)) ((m + 1) * e)).ker →+ (sum_of_iterated_endomorphism τ e).ker where
  toFun f := ⟨∑ j, f.1 j, by
    have h := congrFun ((shift_norm_map_constant τ (m + 1) e (Nat.succ_pos m) hτ f.1).symm.trans
      (AddMonoidHom.mem_ker.1 f.2)) 0
    exact AddMonoidHom.mem_ker.2 h⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f g := Subtype.ext (by simp [Finset.sum_add_distrib])

theorem shift_order_and_kernel_isomorphisms {B : Type*} [AddCommGroup B] (τ : AddMonoid.End B) (d e : ℕ)
    (hd : 0 < d) (hτ : τ ^ e = 1) :
    (shift_end_with_twist τ d) ^ (d * e) = 1 ∧ Nonempty (quotient_ker_one_minus_sigma_mod_range (shift_end_with_twist τ d) (d * e) ≃+ quotient_ker_one_minus_sigma_mod_range τ e) ∧
      Nonempty (quotient_ker_sum_mod_range_one_minus_sigma (shift_end_with_twist τ d) (d * e) ≃+ quotient_ker_sum_mod_range_one_minus_sigma τ e) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ⟨shift_order_divides_de τ (m + 1) e hτ, ⟨?_⟩, ⟨?_⟩⟩
  · refine QuotientAddGroup.congr
      ((sum_of_iterated_endomorphism (shift_end_with_twist τ (m + 1)) ((m + 1) * e)).range.addSubgroupOf (1 - shift_end_with_twist τ (m + 1)).ker)
      ((sum_of_iterated_endomorphism τ e).range.addSubgroupOf (1 - τ).ker) (ker_one_minus_shift_equiv τ (m + 1) hd) ?_
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    ext y
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    exact constant_range_shift_equiv τ (m + 1) e hd hτ y.1
  · let φ := (QuotientAddGroup.mk' ((1 - τ).range.addSubgroupOf (sum_of_iterated_endomorphism τ e).ker)).comp
      (sum_ker_shift_to_ker_tau τ m e hτ)
    have hsurj : Function.Surjective φ := by
      intro y
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
      have hb := AddMonoidHom.mem_ker.1 b.2
      have hmem : (Pi.single 0 b.1 : Fin (m + 1) → B) ∈
          (sum_of_iterated_endomorphism (shift_end_with_twist τ (m + 1)) ((m + 1) * e)).ker := by
        rw [end_ker_mem_iff, shift_norm_map_constant τ (m + 1) e hd hτ]
        funext i
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply]
        exact hb
      refine ⟨⟨Pi.single 0 b.1, hmem⟩, ?_⟩
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      congr 1
      exact Subtype.ext (by show ∑ j, (Pi.single 0 b.1 : Fin (m + 1) → B) j = b.1; simp)
    have existence_of_differentiable_determinant_function : (1 - shift_end_with_twist τ (m + 1)).range.addSubgroupOf
        (sum_of_iterated_endomorphism (shift_end_with_twist τ (m + 1)) ((m + 1) * e)).ker = φ.ker := by
      ext f
      rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
      simp only [φ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact mem_range_one_minus_shift_iff_sum τ m f.1
    exact (QuotientAddGroup.quotientAddEquivOfEq existence_of_differentiable_determinant_function).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
