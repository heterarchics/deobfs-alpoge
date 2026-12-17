import Mathlib

set_option autoImplicit false
namespace derivation_frame_existence.primcodable_structure.monomial_decomposition
open MvPolynomial
variable {σ A : Type} [CommRing A]

theorem hensel_derivative_val_one_factorization {α : σ →₀ ℕ} (h : α ≠ 0) : ∃ i β, α = β + Finsupp.single i 1 ∧ α.degree = β.degree + 1 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h
  obtain ⟨β, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
  exact ⟨i, β, rfl, by rw [map_add, Finsupp.degree_single]⟩

theorem product_eval (d : ℕ) : ∀ α : σ →₀ ℕ, α.degree = d → ∃ w : Fin d → σ, ∏ j, X (w j) = monomial α (1 : A) := by
  induction d with
  | zero => exact fun α h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff α).1 h]; rfl⟩
  | succ d ih =>
    intro α h
    obtain ⟨i, β, rfl, e⟩ := hensel_derivative_val_one_factorization (α := α) (by rintro rfl; simp at h)
    obtain ⟨w, hw⟩ := ih β (by omega)
    exact ⟨Fin.cons i w, by simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hw, monomial_add_single, pow_one, mul_comm]⟩

theorem pad_prefix (d : ℕ) : ∀ α : σ →₀ ℕ, α.degree ≤ d → ∃ w : Fin d → Option σ, ∏ j, (w j).elim 1 X = monomial α (1 : A) := by
  induction d with
  | zero => exact fun α h => ⟨Fin.elim0, by rw [(Finsupp.degree_eq_zero_iff α).1 (Nat.le_zero.1 h)]; rfl⟩
  | succ d ih =>
    intro α h
    by_cases z : α = 0
    · exact ⟨fun _ => none, by rw [z]; exact Finset.prod_const_one⟩
    obtain ⟨i, β, rfl, e⟩ := hensel_derivative_val_one_factorization z
    obtain ⟨w, hw⟩ := ih β (by omega)
    exact ⟨Fin.cons (some i) w, by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hw, monomial_add_single, pow_one, Option.elim_some, mul_comm]⟩

theorem subst_scalar_commute {W : Type} [Fintype W] (v : W → MvPolynomial σ A) (F : MvPolynomial σ A)
    (h : ∀ α ∈ F.support, ∃ w, v w = monomial α 1) : ∃ a : W → A, ∑ w, C (a w) * v w = F := by
  simp only [← smul_eq_C_mul]
  rw [← Submodule.mem_span_range_iff_exists_fun, F.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have := (Submodule.span A (Set.range v)).smul_mem (F.coeff α) (Submodule.subset_span (h α hα))
  rwa [smul_monomial, smul_eq_mul, mul_one] at this

theorem eval_2 [Fintype σ] {d : ℕ} {F : MvPolynomial σ A} (h : F.IsHomogeneous d) :
    ∃ a : (Fin d → σ) → A, ∑ w, C (a w) * ∏ j, X (w j) = F :=
  subst_scalar_commute _ F fun α hα => product_eval d α (by_contra fun c => mem_support_iff.1 hα (h.coeff_eq_zero c))

theorem height_aeval_T [Fintype σ] {d : ℕ} {F : MvPolynomial σ A} (h : F.totalDegree ≤ d) :
    ∃ a : (Fin d → Option σ) → A, ∑ w, C (a w) * ∏ j, (w j).elim 1 X = F :=
  subst_scalar_commute _ F fun α hα => pad_prefix d α ((le_totalDegree hα).trans h)

theorem hom [Fintype σ] {d : ℕ} (a : (Fin d → σ) → A) : (∑ w, C (a w) * ∏ j, X (w j) : MvPolynomial σ A).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun w _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ (fun j => (X (w j) : MvPolynomial σ A)) (fun _ => 1) fun j _ => isHomogeneous_X A _) _

theorem opt {B : Type} [CommRing B] (φ : A →+* B) (o : Option σ) : map φ (o.elim 1 X) = o.elim 1 X := by
  cases o
  exacts [map_one _, map_X _ _]

theorem zero_2 [Fintype σ] {k : Type} [Field k] (φ : A →+* k) (x : σ → k) {N : ℕ} {G P : σ → MvPolynomial σ A} {i : σ}
    (h : X i ^ N = ∑ j, G j * P j) (hx : ∀ j, eval₂ φ x (P j) = 0) : x i = 0 := by
  have := congrArg (eval₂Hom φ x) h
  simp only [map_pow, map_sum, map_mul, coe_eval₂Hom, eval₂_X, hx, mul_zero, Finset.sum_const_zero] at this
  exact eq_zero_of_pow_eq_zero this

end derivation_frame_existence.primcodable_structure.monomial_decomposition
