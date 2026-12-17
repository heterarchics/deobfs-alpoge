import Mathlib
import Proofs.cyclotomic_quotient_cardinality

namespace invariant_function_structure

namespace artin_l_frobenius

namespace shift_operator_exact_sequences

variable {A : Type*} [AddCommGroup A]

private theorem quotient_iso_of_surjective_with_kernel {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

private theorem equiv_commutes_with_iterated_endo {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (alg_equiv_3 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = alg_equiv_3 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (alg_equiv_3 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (alg_equiv_3 ^ i) (alg_equiv_3 (e a))
    rw [ih, he]

private theorem neumann_series_expansion {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    sum_of_iterated_endomorphism τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _

private theorem equiv_commutes_with_neumann_partial_sum {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (alg_equiv_3 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = alg_equiv_3 (e a)) (n : ℕ) (a : A) :
    e (sum_of_iterated_endomorphism σA n a) = sum_of_iterated_endomorphism alg_equiv_3 n (e a) := by
  rw [neumann_series_expansion, neumann_series_expansion, map_sum]
  exact Finset.sum_congr rfl fun i _ => equiv_commutes_with_iterated_endo σA alg_equiv_3 e he i a

private theorem equiv_commutes_with_one_minus_endo {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (alg_equiv_3 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = alg_equiv_3 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - alg_equiv_3) (e a) := by
  change e (a - σA a) = e a - alg_equiv_3 (e a)
  rw [map_sub, he]

private theorem ker_quotient_iso_under_equivariant_endos {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine quotient_iso_of_surjective_with_kernel f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩

private theorem ker_quotient_iso_product_decomposition {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let combined_map_normalized_theta_component : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let psi_natAdd_succ_eq : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine quotient_iso_of_surjective_with_kernel f.ker g.range
    (((QuotientAddGroup.mk' _).comp combined_map_normalized_theta_component).prod ((QuotientAddGroup.mk' _).comp psi_natAdd_succ_eq)) ?_ ?_
  · rintro ⟨q_bracket_bound, pm_identity⟩
    induction q_bracket_bound using QuotientAddGroup.induction_on with
    | H one_le_y_x =>
      induction pm_identity using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((one_le_y_x : A), (y2 : B)) ∈ f.ker := by
          show f ((one_le_y_x : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 one_le_y_x = 0 from one_le_y_x.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (combined_map_normalized_theta_component x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (psi_natAdd_succ_eq x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩

theorem product_endo_quotient_decomposition {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (alg_equiv_3 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, alg_equiv_3 x.2)) (n : ℕ) :
    Nonempty (quotient_ker_one_minus_sigma_mod_range σ n ≃+ quotient_ker_one_minus_sigma_mod_range σA n × quotient_ker_one_minus_sigma_mod_range alg_equiv_3 n) ∧ Nonempty (quotient_ker_sum_mod_range_one_minus_sigma σ n ≃+ quotient_ker_sum_mod_range_one_minus_sigma σA n × quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = alg_equiv_3 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, sum_of_iterated_endomorphism σ n x = (sum_of_iterated_endomorphism σA n x.1, sum_of_iterated_endomorphism alg_equiv_3 n x.2) := fun x =>
    Prod.ext (equiv_commutes_with_neumann_partial_sum σ σA (AddMonoidHom.fst A B) h1 n x)
      (equiv_commutes_with_neumann_partial_sum σ alg_equiv_3 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - alg_equiv_3) x.2) := fun x =>
    Prod.ext (equiv_commutes_with_one_minus_endo σ σA (AddMonoidHom.fst A B) h1 x)
      (equiv_commutes_with_one_minus_endo σ alg_equiv_3 (AddMonoidHom.snd A B) h2 x)
  exact ⟨ker_quotient_iso_product_decomposition (1 - σA) (sum_of_iterated_endomorphism σA n) (1 - alg_equiv_3) (sum_of_iterated_endomorphism alg_equiv_3 n) (1 - σ) (sum_of_iterated_endomorphism σ n) hS hN,
    ker_quotient_iso_product_decomposition (sum_of_iterated_endomorphism σA n) (1 - σA) (sum_of_iterated_endomorphism alg_equiv_3 n) (1 - alg_equiv_3) (sum_of_iterated_endomorphism σ n) (1 - σ) hN hS⟩

theorem equivariant_endo_quotient_iso {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (alg_equiv_3 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = alg_equiv_3 (e a)) :
    Nonempty (quotient_ker_one_minus_sigma_mod_range σA n ≃+ quotient_ker_one_minus_sigma_mod_range alg_equiv_3 n) ∧ Nonempty (quotient_ker_sum_mod_range_one_minus_sigma σA n ≃+ quotient_ker_sum_mod_range_one_minus_sigma alg_equiv_3 n) := by
  have hN : ∀ a, e (sum_of_iterated_endomorphism σA n a) = sum_of_iterated_endomorphism alg_equiv_3 n (e a) :=
    equiv_commutes_with_neumann_partial_sum σA alg_equiv_3 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - alg_equiv_3) (e a) :=
    equiv_commutes_with_one_minus_endo σA alg_equiv_3 e.toAddMonoidHom he
  exact ⟨ker_quotient_iso_under_equivariant_endos (1 - σA) (sum_of_iterated_endomorphism σA n) (1 - alg_equiv_3) (sum_of_iterated_endomorphism alg_equiv_3 n) e hS hN,
    ker_quotient_iso_under_equivariant_endos (sum_of_iterated_endomorphism σA n) (1 - σA) (sum_of_iterated_endomorphism alg_equiv_3 n) (1 - alg_equiv_3) e hN hS⟩

end shift_operator_exact_sequences

end artin_l_frobenius

end invariant_function_structure
