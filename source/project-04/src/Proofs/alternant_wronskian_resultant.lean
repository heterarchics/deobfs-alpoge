import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace derivation_approximation_framework.wronskian_resultant_transcendence_invariance
open Equiv Set Filter

section ring
variable {A A' S I Λ ρ ν : Type} [CommRing A] [CommRing A'] [CommRing S] [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ]
  [Fintype ρ] [DecidableEq ρ] [Fintype ν]

def det_of_composed_matrix (B : ρ → ν → A) (J : ρ → ν) : A := (Matrix.of fun x y => B x (J y)).det
def product_of_dets_over_lambda (B : ρ → ν → A) (J : Λ × ρ → ν) : A := ∏ l, det_of_composed_matrix B fun y => J (l, y)
def sign_of_bool (π : Λ → Perm ρ) : ℤ := ∏ l, (Perm.sign (π l) : ℤ)
def alternant_sum (a : (Λ × ρ → ν) → A) : (Λ × ρ → ν) → A := ∑ π : Λ → Perm ρ, sign_of_bool π • fun J => a (J ∘ prodCongrRight π)
def product_over_index_wronskian_resultant_transcendence_invariance (f : I → ν → A) (J : I → ν) : A := ∏ i, f i (J i)
def ad (u : (ρ → ν) → A) (J₀ : ρ → ν) (i : ρ) (j : ν) : A := u (Function.update J₀ i j)
def rel (u : (ρ → ν) → A) (s : (Λ × ρ → ν) → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) : A :=
  s J * ∏ _l : Λ, ∏ _x : ρ, u J₀ - s (J₀ ∘ Prod.snd) * product_of_dets_over_lambda (ad u J₀) J
def linearized_difference_wronskian_resultant_transcendence_invariance (u : (ρ → ν) → A) (e : ν → A) (J₀ : ρ → ν) (j : ν) : A := e j * u J₀ - ∑ i, e (J₀ i) * ad u J₀ i j

theorem alternant_eval_expansion (a : (Λ × ρ → ν) → A) (J : Λ × ρ → ν) : alternant_sum a J = ∑ π : Λ → Perm ρ, (sign_of_bool π : A) * a (J ∘ prodCongrRight π) := by
  rw [alternant_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun π _ => zsmul_eq_mul _ _

variable (f : A →+* A')
theorem map_mixed_discriminant_single_index (B : ρ → ν → A) (J : ρ → ν) : f (det_of_composed_matrix B J) = det_of_composed_matrix (fun x j => f (B x j)) J := f.map_det _
theorem map_multilinear_product_single_index (a : (Λ × ρ → ν) → A) : f ∘ alternant_sum a = alternant_sum (f ∘ a) := funext fun J => by
  simp only [Function.comp_apply, alternant_eval_expansion, map_sum, map_mul, map_intCast]
theorem map_resultant_two_index_sets (u : (ρ → ν) → A) (s : (Λ × ρ → ν) → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    f (rel u s J₀ J) = rel (f ∘ u) (f ∘ s) J₀ J := by
  simp only [rel, product_of_dets_over_lambda, map_sub, map_mul, map_prod, map_mixed_discriminant_single_index]
  rfl
theorem map_resultant_single_index (u : (ρ → ν) → A) (e : ν → A) (J₀ : ρ → ν) (j : ν) : f (linearized_difference_wronskian_resultant_transcendence_invariance u e J₀ j) = linearized_difference_wronskian_resultant_transcendence_invariance (f ∘ u) (f ∘ e) J₀ j := by
  simp only [linearized_difference_wronskian_resultant_transcendence_invariance, map_sub, map_mul, map_sum]
  rfl

theorem product_dets_leibniz_formula (Y : Λ → Matrix ρ ρ A) : ∏ l, (Y l).det = ∑ π : Λ → Perm ρ, (sign_of_bool π : A) * ∏ p : Λ × ρ, Y p.1 (π p.1 p.2) p.2 := by
  simp only [Matrix.det_apply']
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, sign_of_bool, Int.cast_prod]

theorem multilinear_product_as_iterated_mixed_discriminant (g : Λ × ρ → ν → A) (J : Λ × ρ → ν) : alternant_sum (product_over_index_wronskian_resultant_transcendence_invariance g) J = ∏ l, det_of_composed_matrix (fun x => g (l, x)) fun y => J (l, y) := by
  rw [alternant_eval_expansion]
  refine (product_dets_leibniz_formula fun l => (Matrix.of fun x y => g (l, x) (J (l, y))).transpose).symm.trans ?_
  simp only [Matrix.det_transpose]
  rfl

theorem mixed_discriminant_matrix_scaling (γ : Matrix ρ ρ A) (B : ρ → ν → A) (J : ρ → ν) : det_of_composed_matrix (fun x => ∑ z, γ x z • B z) J = γ.det * det_of_composed_matrix B J := by
  rw [det_of_composed_matrix, det_of_composed_matrix, ← Matrix.det_mul]
  congr 1
  ext x y
  simp [Matrix.mul_apply]

theorem resultant_expansion_identity (B : ρ → ν → A) (J₀ : ρ → ν) (x : ρ) (j : ν) : ∑ i, B x (J₀ i) * ad (det_of_composed_matrix B) J₀ i j = det_of_composed_matrix B J₀ * B x j := by
  have e : ∀ i, ad (det_of_composed_matrix B) J₀ i j = Matrix.cramer (Matrix.of fun x y => B x (J₀ y)) (fun x => B x j) i := fun i => by
    rw [Matrix.cramer_apply, ad, det_of_composed_matrix]
    congr 1
    ext x y
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  simp only [e]
  exact congrFun (Matrix.mulVec_cramer (Matrix.of fun x y => B x (J₀ y)) fun x => B x j) x

theorem resultant_scalar_multiplication_wronskian_resultant_transcendence_invariance (μ : A) (B : ρ → ν → A) (J₀ J : ρ → ν) :
    det_of_composed_matrix B J₀ * det_of_composed_matrix (ad (fun J => μ * det_of_composed_matrix B J) J₀) J = det_of_composed_matrix B J * ∏ _x : ρ, μ * det_of_composed_matrix B J₀ := by
  rw [Finset.prod_const, Finset.card_univ, mul_comm (det_of_composed_matrix B J)]
  refine (Matrix.det_mul _ _).symm.trans ((congrArg Matrix.det ?_).trans (Matrix.det_smul _ _))
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc, ← resultant_expansion_identity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, ad]
  ring

theorem resultant_scalar_vanishes (μ c : A) (B : ρ → ν → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    rel (fun J => μ * det_of_composed_matrix B J) (fun J => c * product_of_dets_over_lambda B J) J₀ J = 0 := by
  rw [rel, mul_assoc, mul_assoc, ← mul_sub, product_of_dets_over_lambda, product_of_dets_over_lambda, product_of_dets_over_lambda, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine mul_eq_zero_of_right _ (sub_eq_zero.2 (Finset.prod_congr rfl fun l _ => (resultant_scalar_multiplication_wronskian_resultant_transcendence_invariance μ B J₀ _).symm))

theorem resultant_span_element_vanishes (μ : A) (B : ρ → ν → A) {e : ν → A} (h : e ∈ Submodule.span A (range B)) (J₀ : ρ → ν) (j : ν) :
    linearized_difference_wronskian_resultant_transcendence_invariance (fun J => μ * det_of_composed_matrix B J) e J₀ j = 0 := by
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x, rfl⟩ := m
    have e := resultant_expansion_identity B J₀ x j
    simp only [linearized_difference_wronskian_resultant_transcendence_invariance, ad, mul_left_comm _ μ, ← Finset.mul_sum] at e ⊢
    rw [e]
    ring
  | zero => simp [linearized_difference_wronskian_resultant_transcendence_invariance]
  | add a b _ _ p q =>
    simp only [linearized_difference_wronskian_resultant_transcendence_invariance, Pi.add_apply, add_mul, Finset.sum_add_distrib] at p q ⊢
    linear_combination p + q
  | smul c a _ p =>
    simp only [linearized_difference_wronskian_resultant_transcendence_invariance, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at p ⊢
    linear_combination c * p

section hom
open MvPolynomial
variable {σ G : Type} [AddCommMonoid G] {w : σ → G} {d d' : G} {u : (ρ → ν) → MvPolynomial σ A}

theorem resultant_weighted_homogeneity {s : (Λ × ρ → ν) → MvPolynomial σ A} (hu : ∀ J, (u J).IsWeightedHomogeneous w d)
    (hs : ∀ J, (s J).IsWeightedHomogeneous w d') (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    (rel u s J₀ J).IsWeightedHomogeneous w (d' + ∑ _l : Λ, ∑ _x : ρ, d) := by
  refine ((hs _).mul (.prod _ _ _ fun _ _ => .prod _ _ _ fun _ _ => hu _)).sub ((hs _).mul (.prod _ _ _ fun l _ => ?_))
  rw [det_of_composed_matrix, Matrix.det_apply']
  refine .sum _ _ _ fun π _ => ?_
  rw [← map_intCast (C : A →+* MvPolynomial σ A)]
  exact .C_mul (.prod _ _ _ fun _ _ => hu _) _

theorem single_resultant_weighted_homogeneity (hu : ∀ J, (u J).IsWeightedHomogeneous w d) (e : ν → A) (J₀ : ρ → ν) (j : ν) :
    (linearized_difference_wronskian_resultant_transcendence_invariance u (C ∘ e) J₀ j).IsWeightedHomogeneous w d :=
  ((hu _).C_mul _).sub (.sum _ _ _ fun _ _ => (hu _).C_mul _)
end hom

variable (A) in
def linear_map_wronskian_resultant_transcendence_invariance : ((Λ × ρ → ν) → A) →ₗ[A] (Λ × ρ → ν) → A where
  toFun := alternant_sum
  map_add' a b := funext fun J => by simp only [alternant_eval_expansion, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := funext fun J => by
    simp only [alternant_eval_expansion, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm c]

variable [Algebra A S]
variable (A) in
def ev (X : I → ν → S) : ((I → ν) → A) →ₗ[A] S := Fintype.linearCombination A (product_over_index_wronskian_resultant_transcendence_invariance X)

theorem ev_entry_is_power (X : I → ν → S) (a : (I → ν) → A) : ev A X a = ∑ J, a J • product_over_index_wronskian_resultant_transcendence_invariance X J := Fintype.linearCombination_apply _ _ _

theorem ev_of_vandermonde_vector (X : I → ν → S) (g : I → ν → A) : ev A X (product_over_index_wronskian_resultant_transcendence_invariance g) = ∏ i, ∑ j, g i j • X i j := by
  rw [ev_entry_is_power, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [product_over_index_wronskian_resultant_transcendence_invariance, Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

theorem ev_reindex_by_equiv (X : I → ν → S) (a : (I → ν) → A) (e : I ≃ I) : ev A X (fun J => a (J ∘ e)) = ev A (X ∘ e) a := by
  rw [ev_entry_is_power, ev_entry_is_power]
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ν)) _ _ fun J => ?_
  exact congrArg (a (J ∘ e) • ·) (e.prod_comp fun i => X i (J i)).symm

theorem ev_of_multilinear_vector (X : Λ × ρ → ν → S) (a : (Λ × ρ → ν) → A) :
    ev A X (alternant_sum a) = ∑ π : Λ → Perm ρ, sign_of_bool π • ev A (X ∘ prodCongrRight π) a := by
  simp only [alternant_sum, map_sum, map_zsmul, ev_reindex_by_equiv]

theorem ev_of_determinant_vector (X : Λ × ρ → ν → S) (B : ρ → ν → A) :
    ev A X (product_of_dets_over_lambda B) = ∏ l, (Matrix.of fun a b => ∑ j, B b j • X (l, a) j).det := by
  have e : product_of_dets_over_lambda B = alternant_sum (product_over_index_wronskian_resultant_transcendence_invariance fun p : Λ × ρ => B p.2) := funext fun J => (multilinear_product_as_iterated_mixed_discriminant (fun p : Λ × ρ => B p.2) J).symm
  rw [e, ev_of_multilinear_vector, product_dets_leibniz_formula]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [ev_of_vandermonde_vector, zsmul_eq_mul]
  rfl

theorem ev_commutes_with_algebra_map_wronskian_resultant_transcendence_invariance {S' : Type} [CommRing S'] [Algebra A S'] (α : S →ₐ[A] S') (X : I → ν → S) (a : (I → ν) → A) :
    α (ev A X a) = ev A (fun i j => α (X i j)) a := by
  simp only [ev_entry_is_power, map_sum, map_smul, product_over_index_wronskian_resultant_transcendence_invariance, map_prod]

theorem element_in_span_is_evaluation {R : Type} [CommRing R] [Algebra A R] (ψ : ν → R) (ι : I → R →ₐ[A] S) {g : S}
    (h : g ∈ ∏ i, (Submodule.span A (range ψ)).map (ι i).toLinearMap) : ∃ a, g = ev A (fun i j => ι i (ψ j)) a := by
  simp only [Submodule.map_span, Submodule.prod_span] at h
  have l := Submodule.span_mono (R := A) (t := range (product_over_index_wronskian_resultant_transcendence_invariance fun i j => ι i (ψ j))) (fun x m => by
    obtain ⟨v, fatou_component, rfl⟩ := (Set.mem_fintype_prod _ x).1 m
    choose y hy e using fatou_component
    choose J left_kernel_of_one_minus_eps using hy
    exact ⟨J, Finset.prod_congr rfl fun i _ => (congrArg (ι i) (left_kernel_of_one_minus_eps i)).trans (e i)⟩) h
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 l
  exact ⟨a, e.symm.trans (ev_entry_is_power _ a).symm⟩
end ring

variable {κ S Λ ρ ν : Type} [Field κ] [Fintype Λ] [DecidableEq Λ] [Fintype ρ] [DecidableEq ρ] [Fintype ν]

theorem linear_combination_injective_of_independent [AddCommGroup S] [Module κ S] {P : ν → S} (li : LinearIndependent κ P) :
    Function.Injective (Fintype.linearCombination κ P) := (injective_iff_map_eq_zero _).2 fun a h =>
  funext (Fintype.linearIndependent_iff.1 li a ((Fintype.linearCombination_apply κ P a).symm.trans h))

theorem finite_gen_submodule_basis_lift {V : Type} [AddCommGroup S] [Module κ S] [AddCommGroup V] [Module κ V] (f : V →ₗ[κ] S) (A : V →ₗ[κ] V)
    (inj : Function.Injective f) {M : Submodule κ S} (fg : M.FG) : ∃ (n : ℕ) (w : Fin n → V), LinearIndependent κ (f ∘ w) ∧
      (∀ i, ∃ a, f a ∈ M ∧ A a = w i) ∧ ∀ a, f a ∈ M → ∃ T : Fin n → κ, ∑ i, T i • w i = A a := by
  have := Module.Finite.iff_fg.2 fg
  have f1 : (M.comap f).FG := Submodule.fg_of_fg_map_injective _ inj
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ M)))
  have : Module.Finite κ (Submodule.span κ ((M.comap f).map A : Set V)) := by
    rw [Submodule.span_eq]
    exact Module.Finite.iff_fg.2 (f1.map _)
  obtain ⟨w, hw, sp, l⟩ := Submodule.exists_fun_fin_finrank_span_eq κ ((M.comap f).map A : Set V)
  exact ⟨_, w, l.map' _ (LinearMap.ker_eq_bot.2 inj), hw, fun a m =>
    (Submodule.mem_span_range_iff_exists_fun κ).1 (sp.ge (Submodule.subset_span ⟨a, m, rfl⟩))⟩

theorem nonvanishing_of_independent_determinant {B : ρ → ν → κ} (h : LinearIndependent κ B) : ∃ J, det_of_composed_matrix B J ≠ 0 := by
  obtain ⟨f, hf, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq κ (range (Matrix.of B).col)
  have e : Fintype.card ρ = Module.finrank κ (Submodule.span κ (range (Matrix.of B).col)) := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact (LinearIndependent.rank_matrix (M := Matrix.of B) h).symm
  choose J left_kernel_of_one_minus_eps using hf
  let q := Fintype.equivFinOfCardEq e
  refine ⟨J ∘ q, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 ?_)).ne_zero⟩
  rw [← funext left_kernel_of_one_minus_eps] at li
  exact li.comp q q.injective

theorem combined_construction [AddCommGroup S] [Module κ S] {P : (Λ × ρ → ν) → S} (li : LinearIndependent κ P) {B : ρ → ν → κ}
    (h_lin_indep_7 : LinearIndependent κ B) {G M : Set S} (h1 : ∑ J, product_over_index_wronskian_resultant_transcendence_invariance (fun p : Λ × ρ => B p.2) J • P J ∈ G)
    (h2 : ∀ x ∈ G, ∃ g : Λ × ρ → ν → κ, (∀ i, g i ∈ Submodule.span κ (range B)) ∧ x = ∑ J, product_over_index_wronskian_resultant_transcendence_invariance g J • P J)
    (h : Submodule.span κ G ≤ Submodule.span κ {a | a ∈ Submodule.span κ G ∧ a ∈ M}) :
    ∃ (a : (Λ × ρ → ν) → κ) (c : κ), ∑ J, a J • P J ∈ M ∧ alternant_sum a ≠ 0 ∧ alternant_sum a = fun J => c * product_of_dets_over_lambda B J := by
  have inj := linear_combination_injective_of_independent li
  have l1 : Submodule.span κ G ≤ ((Submodule.span κ {product_of_dets_over_lambda B}).comap (linear_map_wronskian_resultant_transcendence_invariance κ)).map (Fintype.linearCombination κ P) :=
    Submodule.span_le.2 fun x m => by
      obtain ⟨g, hg, rfl⟩ := h2 x m
      choose γ hγ using fun i => (Submodule.mem_span_range_iff_exists_fun κ).1 (hg i)
      refine ⟨product_over_index_wronskian_resultant_transcendence_invariance g, Submodule.mem_span_singleton.2 ⟨∏ l, (Matrix.of fun x => γ (l, x)).det, funext fun J => ?_⟩,
        Fintype.linearCombination_apply _ _ _⟩
      refine Eq.trans ?_ (multilinear_product_as_iterated_mixed_discriminant g J).symm
      rw [Pi.smul_apply, smul_eq_mul, product_of_dets_over_lambda, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← mixed_discriminant_matrix_scaling]
      exact congrArg (det_of_composed_matrix · _) (funext fun x => hγ (l, x))
  by_contra n
  have q_times_H1_times_exp_le_H1_pi : Submodule.span κ {a | a ∈ Submodule.span κ G ∧ a ∈ M} ≤ (LinearMap.ker (linear_map_wronskian_resultant_transcendence_invariance κ)).map (Fintype.linearCombination κ P) :=
    Submodule.span_le.2 fun x m => by
      obtain ⟨a, ha, rfl⟩ := l1 m.1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨a, by_contra fun z => n ⟨a, c, (Fintype.linearCombination_apply κ P a).subst m.2, z, hc.symm⟩, rfl⟩
  obtain ⟨a, ha, e⟩ := q_times_H1_times_exp_le_H1_pi (h (Submodule.subset_span h1))
  obtain rfl := inj (e.trans (Fintype.linearCombination_apply _ _ _).symm)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := nonvanishing_of_independent_determinant h_lin_indep_7
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => left_kernel_of_one_minus_eps) ((multilinear_product_as_iterated_mixed_discriminant _ (J ∘ Prod.snd)).symm.trans (congrFun ha _))

variable {Q Ω R L : Type} [Field Q] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]

def valuation_reduced_set {O : ValuationSubring Ω} (r : O →+* κ) (ψ : ν → R) (F : Set R) : Set (ν → κ) :=
  {x | ∃ a : ν → O, ∑ j, (a j : Ω) • ψ j ∈ F ∧ x = r ∘ a}

theorem valuation_span_proportionality_main [AddCommGroup S] [Module κ S] {O : ValuationSubring Ω} (r : O →+* κ) (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) {F : Set R}
    (hF : ∀ g ∈ F, ∃ a : ν → O, ∑ j, (a j : Ω) • ψ j = g) {B : ρ → ν → κ} (hB : ∀ x, B x ∈ valuation_reduced_set r ψ F)
    (sp : valuation_reduced_set r ψ F ⊆ Submodule.span κ (range B)) (h_lin_indep_7 : LinearIndependent κ B) (q : L → S)
    (li : LinearIndependent κ (q ∘ product_over_index_wronskian_resultant_transcendence_invariance fun i j => ι i (ψ j)))
    (lc : ∀ a : (Λ × ρ → ν) → O, q (ev Ω (fun i j => ι i (ψ j)) (O.subtype ∘ a)) = ∑ J, r (a J) • q (product_over_index_wronskian_resultant_transcendence_invariance (fun i j => ι i (ψ j)) J))
    (co : ∀ a, q (ev Ω (fun i j => ι i (ψ j)) a) ≠ 0 → ∀ J, a J ∈ O) {M : Set L}
    (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ T : Submodule κ S, T = Submodule.span κ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F) ∧ a = q (∏ i, ι i (g i))} →
      T ≤ Submodule.span κ {a | a ∈ T ∧ a ∈ q '' M}) :
    ∃ (a : (Λ × ρ → ν) → Ω) (a' : (Λ × ρ → ν) → O) (c : κ), ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧
      q (ev Ω (fun i j => ι i (ψ j)) (alternant_sum a)) ≠ 0 ∧ alternant_sum a = O.subtype ∘ a' ∧ r ∘ a' = fun J => c * product_of_dets_over_lambda B J := by
  have key : ∀ a : Λ × ρ → ν → O, q (∏ i, ι i (∑ j, (a i j : Ω) • ψ j)) =
      ∑ J, product_over_index_wronskian_resultant_transcendence_invariance (fun i => r ∘ a i) J • (q ∘ product_over_index_wronskian_resultant_transcendence_invariance fun i j => ι i (ψ j)) J := by
    intro a
    have e : O.subtype ∘ product_over_index_wronskian_resultant_transcendence_invariance a = product_over_index_wronskian_resultant_transcendence_invariance fun i j => (a i j : Ω) := funext fun J => map_prod O.subtype _ _
    have e' := lc (product_over_index_wronskian_resultant_transcendence_invariance a)
    rw [e, ev_of_vandermonde_vector] at e'
    simp only [map_sum, map_smul]
    exact e'.trans (Finset.sum_congr rfl fun J _ => congrArg (· • _) (map_prod r _ _))
  obtain ⟨a₀, c, ⟨g, ceil_ratio_k, eg⟩, n0, eval_map_algebraMap_commutes_congruence_valuation_properties⟩ := combined_construction li h_lin_indep_7 (by
    choose b hb matrix_dim using hB
    exact ⟨fun i => ∑ j, (b i.2 j : Ω) • ψ j, fun i => hb _, by rw [key, funext matrix_dim]⟩) (by
    rintro _ ⟨g, hg, rfl⟩
    choose a idempotent_commutes_with_a using fun i => hF _ (hg i)
    exact ⟨fun i => r ∘ a i, fun i => sp ⟨a i, (idempotent_commutes_with_a i).symm ▸ hg i, rfl⟩, by rw [← key]; simp only [idempotent_commutes_with_a]⟩) (h _ rfl)
  obtain ⟨a, rfl⟩ := hM g ceil_ratio_k
  have z := Fintype.linearIndependent_iff.1 li
  have m := co a fun e => n0 (by rw [show a₀ = 0 from funext (z a₀ (eg.symm.trans e))]; exact map_zero (linear_map_wronskian_resultant_transcendence_invariance κ))
  let a₁ : (Λ × ρ → ν) → O := fun J => ⟨a J, m J⟩
  have e1 : r ∘ a₁ = a₀ := linear_combination_injective_of_independent li ((Fintype.linearCombination_apply _ _ _).trans
    (((lc a₁).symm.trans eg).trans (Fintype.linearCombination_apply _ _ _).symm))
  have e2 : alternant_sum a = O.subtype ∘ alternant_sum a₁ := (map_multilinear_product_single_index O.subtype a₁).symm
  have eval_rename_sum_inr_eq_aeval_map : r ∘ alternant_sum a₁ = alternant_sum a₀ := by rw [map_multilinear_product_single_index, e1]
  refine ⟨a, alternant_sum a₁, c, ceil_ratio_k, fun e => n0 ?_, e2, eval_rename_sum_inr_eq_aeval_map.trans eval_map_algebraMap_commutes_congruence_valuation_properties⟩
  rw [e2, lc] at e
  rw [← eval_rename_sum_inr_eq_aeval_map]
  exact funext (z _ e)

theorem finite_gen_lift_independent_evaluation [Algebra Q Ω] [Algebra Q L] [IsScalarTower Q Ω L] {X : Λ × ρ → ν → L} (li : LinearIndependent Ω (product_over_index_wronskian_resultant_transcendence_invariance X))
    {M : Submodule Q L} (fg : M.FG) : ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω), LinearIndependent Q (fun i => ev Ω X (w i)) ∧
      (∀ i, ∃ a, ev Ω X a ∈ M ∧ alternant_sum a = w i) ∧ ∀ a, ev Ω X a ∈ M → ∃ T : Fin n → Q, ∑ i, T i • w i = alternant_sum a :=
  finite_gen_submodule_basis_lift ((ev Ω X).restrictScalars Q) ((linear_map_wronskian_resultant_transcendence_invariance Ω).restrictScalars Q) (linear_combination_injective_of_independent li) fg

theorem ultrafilter_primes_congruent_one (m : ℕ) (h : 1 < m) : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ⊓ principal {p | p.Prime} ∧ ∀ᶠ p in U, p % m = 1 := by
  have : (atTop ⊓ principal {p : ℕ | p.Prime ∧ p % m = 1}).NeBot := frequently_iff_neBot.1 (frequently_atTop.2 fun n => by
    obtain ⟨p, a, b, c⟩ := Nat.exists_prime_gt_modEq_one n (k := m) (by omega)
    exact ⟨p, b.le, a, (show p % m = 1 % m from c).trans (Nat.mod_eq_of_lt h)⟩)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop ⊓ principal {p : ℕ | p.Prime ∧ p % m = 1})
  exact ⟨U, hU.trans (inf_le_inf_left _ (principal_mono.2 fun _ a => a.1)),
    hU (mem_inf_of_right (mem_principal.2 fun _ a => a.2))⟩

theorem uniform_basis_across_ultrafilter (U : Ultrafilter ℕ) (κ : ℕ → Type) [∀ p, Field (κ p)] (s : ∀ p, Set (ν → κ p)) :
    ∃ (r : ℕ) (B : ∀ p, Fin r → ν → κ p), ∀ᶠ p in U, (∀ x, B p x ∈ s p) ∧ s p ⊆ Submodule.span (κ p) (range (B p)) ∧
      LinearIndependent (κ p) (B p) := by
  obtain ⟨r, hr⟩ := (Ultrafilter.eventually_exists_iff (f := U) (P := fun (r : Fin (Fintype.card ν + 1)) p =>
    ∃ B : Fin r → ν → κ p, (∀ x, B x ∈ s p) ∧ s p ⊆ Submodule.span (κ p) (range B) ∧ LinearIndependent (κ p) B)).1
    (Eventually.of_forall fun p => by
      obtain ⟨f, a, b, c⟩ := Submodule.exists_fun_fin_finrank_span_eq (κ p) (s p)
      exact ⟨⟨_, Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card _))⟩, f, a,
        fun x m => b.ge (Submodule.subset_span m), c⟩)
  exact ⟨r, fun p => Classical.epsilon _, hr.mono fun p h => Classical.epsilon_spec h⟩

open MvPolynomial in
theorem pass [Algebra Q Ω] {U : Filter ℕ} {κ : ℕ → Type} [∀ p, Field (κ p)] {O : ℕ → ValuationSubring Ω} (r : ∀ p, O p →+* κ p)
    (hr : ∀ p a, r p a = 0 → (O p).valuation a < 1) (B : ∀ p, ρ → ν → κ p) {n : ℕ → ℕ} (w : ∀ N, Fin (n N) → (Fin N × ρ → ν) → Ω)
    (T : ℕ → (Σ a, Fin (n a)) → Q) (T' : (Σ a, Fin (n a)) → Q)
    (H : ∀ (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (O p).valuation (P.eval (algebraMap Q Ω ∘ T p)) < 1) → P.eval (algebraMap Q Ω ∘ T') = 0)
    (h : ∀ N, ∀ᶠ p in U, ∃ (a : (Fin N × ρ → ν) → O p) (c : κ p), ∑ i, T p ⟨N, i⟩ • w N i = (O p).subtype ∘ a ∧
      r p ∘ a = fun J => c * product_of_dets_over_lambda (B p) J) (J₀ : ρ → ν) :
    (∀ N J, rel (fun J => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) (∑ i, T' ⟨N, i⟩ • w N i) J₀ J = 0) ∧
      ∀ e : ν → Ω, (∀ᶠ p in U, ∃ e' : ν → O p, e = (O p).subtype ∘ e' ∧ r p ∘ e' ∈ Submodule.span (κ p) (range (B p))) →
        ∀ j, linearized_difference_wronskian_resultant_transcendence_invariance (fun J => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) e J₀ j = 0 := by
  let x : ∀ N, (Fin N × ρ → ν) → MvPolynomial (Σ a, Fin (n a)) Ω := fun N J => ∑ i, C (w N i J) * X ⟨N, i⟩
  have hx : ∀ N J, (x N J).IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) (Finsupp.single N 1) := fun N J =>
    .sum _ _ _ fun i _ => (isWeightedHomogeneous_X _ _ (⟨N, i⟩ : Σ a, Fin (n a))).C_mul _
  have ex : ∀ (t : (Σ a, Fin (n a)) → Q) N, eval (algebraMap Q Ω ∘ t) ∘ x N = ∑ i, t ⟨N, i⟩ • w N i := fun t N =>
    funext fun J => by
      simp only [x, Function.comp_apply, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  have exists_weight_one : ∀ t : (Σ a, Fin (n a)) → Q, (eval (algebraMap Q Ω ∘ t) ∘ fun J : ρ → ν => x 1 (J ∘ Prod.snd)) =
      fun J => (∑ i, t ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd) := fun t => funext fun J => congrFun (ex t 1) _
  have h1 : ∀ᶠ p in U, ∃ (a : (ρ → ν) → O p) (c : κ p), (fun J : ρ → ν => (∑ i, T p ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) =
      (O p).subtype ∘ a ∧ r p ∘ a = fun J => c * det_of_composed_matrix (B p) J := (h 1).mono fun p ⟨a, c, e, e'⟩ =>
    ⟨fun J => a (J ∘ Prod.snd), c, funext fun J => congrFun e _, funext fun J =>
      (congrFun e' _).trans (congrArg (c * ·) (Fin.prod_univ_one _))⟩
  refine ⟨fun N J => ?_, fun e he j => ?_⟩
  · rw [← exists_weight_one, ← ex, ← map_resultant_two_index_sets]
    refine H _ _ (resultant_weighted_homogeneity (fun _ => hx 1 _) (hx N) J₀ J) ((h1.and (h N)).mono ?_)
    rintro p ⟨⟨a, c, e1, e2⟩, a', c', eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains⟩
    rw [map_resultant_two_index_sets, exists_weight_one, ex, e1, eval_rename_sum_inr_eq_aeval_map, ← map_resultant_two_index_sets]
    exact hr p _ (by rw [map_resultant_two_index_sets, e2, bounded_rational_projection_with_lifting_main_implication_chains, resultant_scalar_vanishes])
  · have ring_hom_preserves_poly_eval : ∀ t : (Σ a, Fin (n a)) → Ω, eval t ∘ (C ∘ e) = e := fun t => funext fun j => eval_C _
    rw [← exists_weight_one, ← ring_hom_preserves_poly_eval (algebraMap Q Ω ∘ T'), ← map_resultant_single_index]
    refine H _ _ (single_resultant_weighted_homogeneity (fun _ => hx 1 _) e J₀ j) ((h1.and he).mono ?_)
    rintro p ⟨⟨a, c, e1, e2⟩, e', eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains⟩
    rw [map_resultant_single_index, exists_weight_one, ring_hom_preserves_poly_eval, e1, eval_rename_sum_inr_eq_aeval_map, ← map_resultant_single_index]
    exact hr p _ (by rw [map_resultant_single_index, e2, resultant_span_element_vanishes _ _ bounded_rational_projection_with_lifting_main_implication_chains])

theorem proportional_if_cross_ratio_zero {u : (ρ → ν) → Ω} {s : (Λ × ρ → ν) → Ω} {J₀ : ρ → ν} (u0 : u J₀ ≠ 0) (s0 : s ≠ 0) (h : ∀ J, rel u s J₀ J = 0) :
    ∃ g ≠ (0 : Ω), s = g • product_of_dets_over_lambda (ad u J₀) := by
  have p0 : ∏ _l : Λ, ∏ _x : ρ, u J₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => u0
  have e : s = (s (J₀ ∘ Prod.snd) / ∏ _l : Λ, ∏ _x : ρ, u J₀) • product_of_dets_over_lambda (ad u J₀) := funext fun J => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff p0]
    exact sub_eq_zero.1 (h J)
  exact ⟨_, fun z => s0 (by rw [e, z, zero_smul]), e⟩

theorem algebraic_independent_cons {ψ : ν → R} (li : LinearIndependent Ω ψ) {A : ρ → ν → Ω} {J : ρ → ν} (h : det_of_composed_matrix A J ≠ 0) :
    LinearIndependent Ω fun b => ∑ j, A b j • ψ j := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have z := Fintype.linearIndependent_iff.1 li (fun j => ∑ b, c b * A b j) (by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simpa only [Finset.smul_sum] using hc)
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h (funext fun y => z (J y)))

theorem vanishing_dual_implies_span_membership (ψ : ν → R) {u : (ρ → ν) → Ω} {J₀ : ρ → ν} (u0 : u J₀ ≠ 0) {e : ν → Ω} (h : ∀ j, linearized_difference_wronskian_resultant_transcendence_invariance u e J₀ j = 0) :
    ∑ j, e j • ψ j ∈ Submodule.span Ω (range fun b => ∑ j, ad u J₀ b j • ψ j) := by
  refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun i => e (J₀ i) / u J₀, ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_eq_iff u0]
  exact (sub_eq_zero.1 (h j)).symm

theorem ratio_field_of_valuation_conditions {r : ℕ} {ψ : Fin r → R} (li : LinearIndependent Ω ψ) {E : Submodule Ω R} (e0 : E ≠ ⊥)
    (le : E ≤ Submodule.span Ω (range ψ)) (top : IntermediateField.adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤) :
    0 < r ∧ IntermediateField.adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤ := by
  have poly_f : 0 < r := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [range_eq_empty, Submodule.span_empty] at le
    exact e0 (le_bot_iff.1 le))
  have key : ∀ g ∈ Submodule.span Ω (range ψ), g / ψ ⟨0, poly_f⟩ ∈ IntermediateField.adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} := by
    intro g hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hg
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [smul_div_assoc]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} ⟨i, _, rfl⟩)
  refine ⟨poly_f, top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))⟩
  rintro _ ⟨g, hg, g', hg', rfl⟩
  rw [← div_div_div_cancel_right₀ (li.ne_zero ⟨0, poly_f⟩) g g']
  exact div_mem (key g (le hg)) (key g' (le hg'))

end derivation_approximation_framework.wronskian_resultant_transcendence_invariance
