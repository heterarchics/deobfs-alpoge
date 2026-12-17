module
public import Proofs.valuation_ring_specialization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.bounded_polynomial_transfer
open MvPolynomial

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : coordinate_function_structure law V)

def open_set_ideal (A : Set V) (o : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) κ) :=
  ⨅ p : {p : V × (Fin (r + 1) → κ) // p.1 ∈ A ∧ c.Has p.1 p.2 ∧ p.2 o = 1}, RingHom.ker (eval p.1.2)

def independent_on_subset_def (A : Set V) (o : Fin (r + 1)) {m : ℕ} (i : Fin m → Fin (r + 1)) : Prop :=
  ∀ Q : MvPolynomial (Fin m) κ, (∀ v ∈ A, ∀ x, c.Has v x → x o = 1 → eval (x ∘ i) Q = 0) → Q = 0

def dim (A : Set V) : ℕ :=
  open Classical in Nat.findGreatest (fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), independent_on_subset_def c A o i) (r + 1)

variable {c}

theorem vanishing_ideal_mem_iff_vanishing_ideal_transcendence {A : Set V} {o : Fin (r + 1)} {Q : MvPolynomial (Fin (r + 1)) κ} :
    Q ∈ open_set_ideal c A o ↔ ∀ v ∈ A, ∀ x, c.Has v x → x o = 1 → eval x Q = 0 := by
  simp only [open_set_ideal, Submodule.mem_iInf, RingHom.mem_ker, Subtype.forall, Prod.forall]
  exact ⟨fun h v boolean_component_weight x hx ho => h v x ⟨boolean_component_weight, hx, ho⟩, fun h v x ⟨boolean_component_weight, hx, ho⟩ => h v boolean_component_weight x hx ho⟩

theorem dim_achieved {A : Set V} (hA : A.Nonempty) :
    ∃ (o : Fin (r + 1)) (i : Fin (dim c A) → Fin (r + 1)), independent_on_subset_def c A o i := by
  classical
  obtain ⟨v, boolean_component_weight⟩ := hA
  obtain ⟨x, hx⟩ := c.common_zero_gives_projective_point v
  obtain ⟨o, ho⟩ : ∃ o, x o ≠ 0 := by
    by_contra h
    push_neg at h
    exact c.ne_zero hx (funext h)
  have hy : c.Has v ((x o)⁻¹ • x) := (c.torsor_equiv_characterization hx).2 ⟨_, inv_ne_zero ho, rfl⟩
  have hyo : ((x o)⁻¹ • x) o = 1 := by simp [ho]
  have h0 : ∃ (o : Fin (r + 1)) (i : Fin 0 → Fin (r + 1)), independent_on_subset_def c A o i := by
    refine ⟨o, Fin.elim0, fun Q hQ => ?_⟩
    have h := hQ v boolean_component_weight _ hy hyo
    rw [eq_C_of_isEmpty Q] at h ⊢
    simpa using h
  exact Nat.findGreatest_spec (P := fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), independent_on_subset_def c A o i)
    (Nat.zero_le _) h0

theorem dim_maximality {A : Set V} {m : ℕ} (hm : dim c A < m) (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)) :
    ¬ independent_on_subset_def c A o i := by
  classical
  intro hind
  by_cases h_m_le_n : m ≤ r + 1
  · exact Nat.findGreatest_is_greatest
      (P := fun m => ∃ (o : Fin (r + 1)) (i : Fin m → Fin (r + 1)), independent_on_subset_def c A o i) hm h_m_le_n ⟨o, i, hind⟩
  · obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simpa using not_le.1 h_m_le_n)
    have h := hind (X a - X b) fun v _ x _ _ => by simp [heq]
    exact hab (X_injective (sub_eq_zero.1 h))

namespace quotient_trdeg_lemmas

lemma aeval_quotient_eq_rename_quotient_trdeg_lemmas {N m : ℕ} (P : Ideal (MvPolynomial (Fin N) κ)) (j : Fin m → Fin N)
    (Q : MvPolynomial (Fin m) κ) :
    aeval ((fun k => Ideal.Quotient.mk P (X k)) ∘ j) Q = Ideal.Quotient.mk P (rename j Q) := by
  rw [← aeval_rename]
  show _ = Ideal.Quotient.mkₐ κ P (rename j Q)
  conv_rhs => rw [aeval_unique (Ideal.Quotient.mkₐ κ P)]
  rfl

lemma adjoin_quotient_vars_is_top {N : ℕ} (P : Ideal (MvPolynomial (Fin N) κ)) :
    Algebra.adjoin κ (Set.range fun k => Ideal.Quotient.mk P (X k)) = ⊤ := by
  have : (Set.range fun k => Ideal.Quotient.mk P (X k)) = Ideal.Quotient.mkₐ κ P '' Set.range X := by
    rw [← Set.range_comp]; rfl
  rw [this, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top, AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective κ P

lemma exists_algebraically_independent_subset_quotient_trdeg_lemmas {B : Type} [CommRing B] [IsDomain B] [Algebra κ B] {N : ℕ} (g : Fin N → B)
    (hg : Algebra.adjoin κ (Set.range g) = ⊤) {m : ℕ} (hm : (m : Cardinal) ≤ Algebra.trdeg κ B) :
    ∃ j : Fin m → Fin N, AlgebraicIndependent κ (g ∘ j) := by
  have : FaithfulSMul κ B := (faithfulSMul_iff_algebraMap_injective κ B).2 (algebraMap κ B).injective
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range g)) B := ⟨fun b => by
    have hb : b ∈ Algebra.adjoin κ (Set.range g) := by rw [hg]; exact Algebra.mem_top
    exact isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range g)) (⟨b, hb⟩ : Algebra.adjoin κ (Set.range g))⟩
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := exists_isTranscendenceBasis_subset (R := κ) (Set.range g)
  rw [← ht.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hm
  obtain ⟨e⟩ := hm
  choose f hf using fun b : t => height_one_spectrum_of_maximal b.2
  refine ⟨f ∘ e, ?_⟩
  have : g ∘ f ∘ e = ((↑) : t → B) ∘ e := funext fun a => hf (e a)
  rw [this]
  exact ht.1.comp e e.injective

lemma prime_ideal_eq_by_trdeg_squeeze {N d : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) κ)} [P₀.IsPrime] [P.IsPrime]
    (hle : P₀ ≤ P) (hP : (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin N) κ ⧸ P))
    (hP₀ : Algebra.trdeg κ (MvPolynomial (Fin N) κ ⧸ P₀) ≤ d) : P₀ = P := by
  obtain ⟨j, hj⟩ := exists_algebraically_independent_subset_quotient_trdeg_lemmas _ (adjoin_quotient_vars_is_top P) hP
  obtain ⟨φ, h_quotient_aeval_eq⟩ : ∃ φ : (MvPolynomial (Fin N) κ ⧸ P₀) →ₐ[κ] (MvPolynomial (Fin N) κ ⧸ P),
      ∀ p, φ (Ideal.Quotient.mk P₀ p) = Ideal.Quotient.mk P p :=
    ⟨Ideal.Quotient.factorₐ κ hle, fun _ => rfl⟩
  have hφ : ∀ Q : MvPolynomial (Fin d) κ, φ (aeval ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j) Q) =
      aeval ((fun k => Ideal.Quotient.mk P (X k)) ∘ j) Q := by
    intro Q
    rw [aeval_quotient_eq_rename_quotient_trdeg_lemmas, aeval_quotient_eq_rename_quotient_trdeg_lemmas, h_quotient_aeval_eq]
  have sieve_bound : AlgebraicIndependent κ ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j) := by
    intro Q₁ Q₂ h
    apply hj
    rw [← hφ, ← hφ, h]
  by_contra kernel_nonzero
  obtain ⟨f, hfP, h_strict_lt⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle kernel_nonzero)
  have hb₀ : Ideal.Quotient.mk P₀ f ≠ 0 := fun h => h_strict_lt (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have existence_of_differentiable_determinant_function : Ideal.Quotient.mk P₀ f ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, h_quotient_aeval_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hfP
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j)))
      (Ideal.Quotient.mk P₀ f) := by
    by_contra ht
    have h := ((sieve_bound.option_iff_transcendental _).2 ht).cardinalMk_le_trdeg.trans hP₀
    rw [Cardinal.mk_option, Cardinal.mk_fin] at h
    exact absurd (by exact_mod_cast h : d + 1 ≤ d) (Nat.not_succ_le_self d)
  obtain ⟨s, hs, hs₀⟩ := (Submodule.ne_bot_iff _).1 (Ideal.under_ne_bot_of_algebraic_mem hb₀ existence_of_differentiable_determinant_function halg)
  have hs' : φ (s : MvPolynomial (Fin N) κ ⧸ P₀) = 0 := RingHom.mem_ker.1 (Ideal.mem_comap.1 hs)
  have hsr : (s : MvPolynomial (Fin N) κ ⧸ P₀) ∈ (aeval (R := κ) ((fun k => Ideal.Quotient.mk P₀ (X k)) ∘ j)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact s.2
  obtain ⟨G, hG⟩ := (AlgHom.mem_range _).1 hsr
  have hG₀ : G = 0 := hj (by rw [map_zero, ← hφ, hG]; exact hs')
  exact hs₀ (Subtype.ext (by simp [← hG, hG₀]))

end quotient_trdeg_lemmas

open quotient_trdeg_lemmas in
theorem trdeg_le_dim_for_containing_prime {A : Set V} {o : Fin (r + 1)} (P : Ideal (MvPolynomial (Fin (r + 1)) κ)) [P.IsPrime]
    (hP : open_set_ideal c A o ≤ P) : Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) ≤ dim c A := by
  by_contra h
  push_neg at h
  have h₁ : ((dim c A + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) := by
    rw [Nat.cast_succ]
    exact (Cardinal.add_one_le_succ _).trans (Order.succ_le_of_lt h)
  obtain ⟨j, hj⟩ := exists_algebraically_independent_subset_quotient_trdeg_lemmas _ (adjoin_quotient_vars_is_top P) h₁
  refine dim_maximality (c := c) (A := A) (lt_add_one (dim c A)) o j fun Q hQ => hj ?_
  rw [map_zero, aeval_quotient_eq_rename_quotient_trdeg_lemmas, Ideal.Quotient.eq_zero_iff_mem]
  exact hP (vanishing_ideal_mem_iff_vanishing_ideal_transcendence.2 fun v boolean_component_weight x hx ho => by rw [eval_rename]; exact hQ v boolean_component_weight x hx ho)

variable (c) in
theorem finite_primes_with_trdeg_ge_dim (A : Set V) (o : Fin (r + 1)) :
    {P : Ideal (MvPolynomial (Fin (r + 1)) κ) | P.IsPrime ∧ open_set_ideal c A o ≤ P ∧
      (dim c A : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P)}.Finite := by
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (open_set_ideal c A o)).subset ?_
  rintro P ⟨hP, hle, hdim⟩
  obtain ⟨P₀, hP₀, h_poly_shift⟩ := Ideal.exists_minimalPrimes_le hle
  have : P₀.IsPrime := hP₀.1.1
  rwa [← quotient_trdeg_lemmas.prime_ideal_eq_by_trdeg_squeeze h_poly_shift hdim (trdeg_le_dim_for_containing_prime P₀ hP₀.1.2)]

end valuation_height_bounds_4.derivation_height_main.bounded_polynomial_transfer
