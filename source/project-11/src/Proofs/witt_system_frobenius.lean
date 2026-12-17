import Proofs.witt_vector_monomial_evaluation_2
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Proofs.hensel_lifting_witt

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition.witt_vector_irreducible_factorization
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section valuation_linear_combination_transcendence
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem aeval_comp_rename_x (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  · intro i; cases i <;> simp [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

theorem map_rename_eq_rename_map (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (φ ∘ c) (φ ∘ x) f := by
  rw [← aeval_comp_rename_x]; rfl

theorem map_aeval_eq_aeval (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (polynomial_eval_via_hom c x Θ a) = polynomial_eval_via_hom (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [polynomial_eval_via_hom, Polynomial.hom_eval₂, aeval_comp_rename_x]

theorem avoid_ideal_preserved_under_map {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem witt_system_preserved_under_map {Φ B : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ B) (φ : S →+* S') {c : γ →
    S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : hensel_lifting_filtration.is_solution_def 𝓜 c T Θ v) :
    hensel_lifting_filtration.is_solution_def 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_rename_eq_rename_map]; exact h1.map φ, by rw [← map_aeval_eq_aeval, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_rename_eq_rename_map, ← map_aeval_eq_aeval, ← map_mul, h3 f]

end valuation_linear_combination_transcendence

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem verschiebung_frobenius_mul_identity (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem frobenius_iterate_coeff_zero_witt_vector_irreducible_factorization_3 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem witt_vector_unit_coeff_zero_cancellation [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, verschiebung_frobenius_mul_identity]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, frobenius_iterate_coeff_zero_witt_vector_irreducible_factorization_3, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem hensel_lemma_witt_vectors [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (witt_vector_unit_coeff_zero_cancellation hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem truncate_eq_implies_congruent {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : number_field_height_closure.witt_vector_prefix_eq n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem equiv_implies_truncate_eq {n : ℕ} {a b : WittVector p R} (h : number_field_height_closure.witt_vector_prefix_eq n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def irreducible_factors_list (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def monic_irreducible_factor (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (irreducible_factors_list q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (irreducible_factors_list q).get i * Polynomial.C (Ring.inverse ((irreducible_factors_list q).get i).leadingCoeff)

def product_of_other_monic_factors (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (irreducible_factors_list q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, monic_irreducible_factor q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem factor_divides_q (i : Fin (irreducible_factors_list q).length) : (irreducible_factors_list q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem factor_is_irreducible (i : Fin (irreducible_factors_list q).length) :
    Irreducible ((irreducible_factors_list q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem factor_leading_coeff_is_unit (hq : q.Monic) (i : Fin (irreducible_factors_list q).length) :
    IsUnit ((irreducible_factors_list q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := factor_divides_q i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem inverse_leading_coeff_is_unit (hq : q.Monic) (i : Fin (irreducible_factors_list q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((irreducible_factors_list q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (factor_leading_coeff_is_unit hq i).unit ▸
    (factor_leading_coeff_is_unit hq i).unit⁻¹.isUnit)

theorem monic_factor_is_monic (hq : q.Monic) (i : Fin (irreducible_factors_list q).length) :
    (monic_irreducible_factor q i).Monic := by
  have hu := factor_leading_coeff_is_unit hq i
  unfold monic_irreducible_factor Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem monic_factor_is_irreducible (hq : q.Monic) (i : Fin (irreducible_factors_list q).length) :
    Irreducible (monic_irreducible_factor q i) :=
  (associated_mul_unit_right ((irreducible_factors_list q).get i) _ (inverse_leading_coeff_is_unit hq i)).irreducible_iff.mp
    (factor_is_irreducible i)

theorem product_of_monic_factors_equals_q (hq : q.Monic) : ∏ i, monic_irreducible_factor q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => monic_factor_is_monic hq i) hq ?_
  have h1 : Associated (∏ i, monic_irreducible_factor q i) (∏ i, (irreducible_factors_list q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (inverse_leading_coeff_is_unit hq i)
  have h2 : ∏ i, (irreducible_factors_list q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, irreducible_factors_list, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem factor_times_cofactor_equals_q (hq : q.Monic) (i : Fin (irreducible_factors_list q).length) :
    monic_irreducible_factor q i * product_of_other_monic_factors q i = q := by
  rw [product_of_other_monic_factors, Finset.mul_prod_erase _ _ (Finset.mem_univ i), product_of_monic_factors_equals_q hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem total_degree_bound_under_linear_substitution {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem aeval_totalDegree_le_witt_vector_irreducible_factorization_2 {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
        (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [mv_polynomial_eval_hom_multivariate_polynomial_homogeneous, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact total_degree_bound_under_linear_substitution _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem option_equiv_total_degree_bound_witt_vector_irreducible_factorization_3 {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem aeval_option_equiv_symm_formula {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irreducible_preserved_under_retraction {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have h_rk_apply : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have kernel_nonzero : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ kernel_nonzero
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, h_rk_apply] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, h_rk_apply]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section combinatorial_structure_probabilistic_independence_bounds_2
variable (k : Type) [Field k] (s n : ℕ)

abbrev mv_polynomial_fin_s_n : Type := computable_with_exp_bound k fun _ : Fin s => n

abbrev fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 : Type := FractionRing (mv_polynomial_fin_s_n k s n)

def zero_index_embedding (hn : 0 < n) (l : Fin s) : tree_node_tree_pullback_submodule fun _ : Fin s => n := ⟨(l, 0), hn⟩

def lift_to_power_ring (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] mv_polynomial_fin_s_n k s n :=
  rename (zero_index_embedding s n hn)

def witt_vector_to_mv_poly_alg_hom : mv_polynomial_fin_s_n k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem witt_vector_mv_poly_retraction_comp_id (hn : 0 < n) :
    (witt_vector_to_mv_poly_alg_hom k s n).toRingHom.comp (lift_to_power_ring k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (witt_vector_to_mv_poly_alg_hom k s n).comp (lift_to_power_ring k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, lift_to_power_ring, rename_X, witt_vector_to_mv_poly_alg_hom, aeval_X]
      simp [zero_index_embedding]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem mv_poly_to_witt_vector_injective (hn : 0 < n) : Function.Injective (lift_to_power_ring k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [zero_index_embedding] using congrArg (fun v : tree_node_tree_pullback_submodule (fun _ : Fin s => n) => v.1.1) h

def mv_poly_to_witt_poly_ring_hom (hn : 0 < n) : MvPolynomial (Fin s) k →+* fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 k s n :=
  (algebraMap (mv_polynomial_fin_s_n k s n) (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 k s n)).comp (lift_to_power_ring k s n hn).toRingHom

def map_coefficient_polynomial_to_witt_poly (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (irreducible_factors_list q).length) : Polynomial (fraction_ring_of_mv_poly_witt_vector_irreducible_factorization_3 k s n) :=
  (monic_irreducible_factor q i).map (mv_poly_to_witt_poly_ring_hom k s n hn)

theorem mapped_coefficient_polynomial_irreducible {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (irreducible_factors_list q).length) : Irreducible (map_coefficient_polynomial_to_witt_poly k s n q hn i) := by
  rw [map_coefficient_polynomial_to_witt_poly, mv_poly_to_witt_poly_ring_hom, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((monic_factor_is_monic hq i).map _)).mp
    (irreducible_preserved_under_retraction _ _ (witt_vector_mv_poly_retraction_comp_id k s n hn) (monic_factor_is_monic hq i)
      (monic_factor_is_irreducible hq i))

end combinatorial_structure_probabilistic_independence_bounds_2

section weighted_homogenization_evaluation
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : number_field_height_closure.recursive_system_structure γ s Φ Unit)
  (c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))

def aeval_sum_elim : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => C ((c g).coeff 0)) X

def specialized_m_poly : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := aeval_sum_elim (s := s) c 𝓜.dl

def mapped_W_polynomial : Polynomial (MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := 𝓜.W.map (aeval_sum_elim c)

theorem mapped_W_is_monic : (mapped_W_polynomial 𝓜 c).Monic := 𝓜.monic.1.map _

theorem unit_coer {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (ψ : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S) :
    (ψ : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem reduce_mod_I_commutes_with_aeval {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (ψ : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (aeval_sum_elim c f) := by
  have h := map_rename_eq_rename_map (ψ : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [unit_coer] at h
  rw [aeval_sum_elim]
  exact h.symm

theorem poly_aeval_reduce_mod_I {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (ψ : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    polynomial_eval_via_hom (fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (aeval_sum_elim c)).map (ψ : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, polynomial_eval_via_hom, aeval_sum_elim, aeval_comp_rename_x,
      unit_coer]
  rfl

abbrev witt_vector_map_of_generator (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S) (c g)

theorem witt_vector_constant_coeff_of_map (S : Type) [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] :
    WittVector.constantCoeff ∘ witt_vector_map_of_generator c S = fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def teichmuller_alg_hom {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : witt_vector_family p (Fin s) S) :
    MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S :=
  aeval fun l => (T l).coeff 0

theorem mv_polynomial_coeff_zero_eval {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (T : witt_vector_family p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c S) T f).coeff 0 = teichmuller_alg_hom T (aeval_sum_elim c f) := by
  have h := map_rename_eq_rename_map WittVector.constantCoeff (witt_vector_map_of_generator c S) T f
  rw [witt_vector_constant_coeff_of_map] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => teichmuller_alg_hom T (X l) := by
    funext l; simp [teichmuller_alg_hom]
  rw [← WittVector.constantCoeff_apply, h, hx, reduce_mod_I_commutes_with_aeval]

theorem coeff_zero_poly_aeval_reduce_mod_I {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    (T : witt_vector_family p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (polynomial_eval_via_hom (witt_vector_map_of_generator c S) T θ a).coeff 0 =
      ((a.map (aeval_sum_elim c)).map (teichmuller_alg_hom T : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* S)).eval
        (θ.coeff 0) := by
  have h := map_aeval_eq_aeval WittVector.constantCoeff (witt_vector_map_of_generator c S) T θ a
  rw [witt_vector_constant_coeff_of_map] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => teichmuller_alg_hom T (X l) := by
    funext l; simp [teichmuller_alg_hom]
  rw [← WittVector.constantCoeff_apply, h, hx, poly_aeval_reduce_mod_I, WittVector.constantCoeff_apply]

variable {c}

theorem hensel_lift_exists_witt_vector_irreducible_factorization_2 {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) {F : Type} [Field F] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F] (T : witt_vector_family p (Fin s) F) (r :
        F)
    (hd : teichmuller_alg_hom T (specialized_m_poly 𝓜 c) ≠ 0)
    (hr : ((mapped_W_polynomial 𝓜 c).map (teichmuller_alg_hom T : MvPolynomial (Fin s) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : witt_vector_family p Φ F), Θ.coeff 0 = r ∧ jacobi_tree_truncation 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F).injective p
  have h_t_mem_invariant : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F ((c g).coeff 0)) :=
    avoid_ideal_preserved_under_map ((algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F).comp WittVector.constantCoeff) hc
  have h_is_unit : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F ((c g).coeff 0))
      (fun l => teichmuller_alg_hom T (X l)) 𝓜.dl) := by
    rw [reduce_mod_I_commutes_with_aeval]; exact hd.isUnit
  have h_w_nonneg : polynomial_eval_via_hom
      (fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F ((c g).coeff 0)) (fun l => teichmuller_alg_hom T (X l)) r
      𝓜.W = 0 := by
    rw [poly_aeval_reduce_mod_I]; exact hr
  have homogeneous_poly_deriv_at_zero := (hM F _ _ r (fun f => ↑h_is_unit.unit⁻¹ * polynomial_eval_via_hom (fun g => algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F
    ((c g).coeff 0)) (fun l => teichmuller_alg_hom T (X l)) r (𝓜.el f)) h_t_mem_invariant h_is_unit h_w_nonneg
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [poly_aeval_reduce_mod_I] at homogeneous_poly_deriv_at_zero
  obtain ⟨Θ, hΘ, h_cast_nonneg_4⟩ := hensel_lifting_filtration.hensel_lemma_witt_main_result p F 1 (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous
      (witt_vector_map_of_generator c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (polynomial_eval_via_hom (witt_vector_map_of_generator c F) T _ 𝓜.W).coeff 0 = 0
      rw [coeff_zero_poly_aeval_reduce_mod_I, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((polynomial_eval_via_hom (witt_vector_map_of_generator c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [coeff_zero_poly_aeval_reduce_mod_I, WittVector.teichmuller_coeff_zero]
      exact homogeneous_poly_deriv_at_zero)
  have hdl : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) T 𝓜.dl) :=
    witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 (by rw [mv_polynomial_coeff_zero_eval]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * polynomial_eval_via_hom (witt_vector_map_of_generator c F) T Θ (𝓜.el f),
    (h_cast_nonneg_4 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def truncate_teichmuller {F : Type} [CommRing F] (n : ℕ) (T : witt_vector_family p (Fin s) F) : witt_vector_family p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem hensel_lift_truncation {I : Ideal (MvPolynomial γ ℤ)} (hM : root_system_properties_multivariate_polynomial_homogeneous 𝓜 I)
    (hc : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F]
    {T : witt_vector_family p (Fin s) F} {Θ : WittVector p F} {v : witt_vector_family p Φ F} (h : jacobi_tree_truncation 𝓜 p c T Θ v) :
    ∃ (tiling_type : WittVector p F) (v' : witt_vector_family p Φ F), jacobi_tree_truncation 𝓜 p c (truncate_teichmuller n T) tiling_type v' ∧
      tiling_type.coeff 0 = Θ.coeff 0 ∧ ∀ f, number_field_height_closure.witt_vector_prefix_eq n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F).injective p
  obtain ⟨hdl, hW, slope_eq_lambda⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ truncate_teichmuller n T = tr ∘ T := funext fun l =>
    equiv_implies_truncate_eq fun j hj => by simp [truncate_teichmuller, hj]
  have h_t_mem_invariant : ideal_vanishes_at_point_multivariate_polynomial_homogeneous I (witt_vector_map_of_generator c F) :=
    avoid_ideal_preserved_under_map (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) F)) hc
  have bounded_integral_power_and_root : ∀ θ a, tr (polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) θ a) =
      tr (polynomial_eval_via_hom (witt_vector_map_of_generator c F) T θ a) := fun θ a => by
    rw [map_aeval_eq_aeval, map_aeval_eq_aeval, hT]
  have hat : ∀ f, tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) (truncate_teichmuller n T) f) =
      tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) T f) := fun f => by
    rw [map_rename_eq_rename_map, map_rename_eq_rename_map, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    truncate_eq_implies_congruent h 0 hn
  have homogeneous_poly_deriv_at_zero := (hM _ (witt_vector_map_of_generator c F) T Θ v h_t_mem_invariant hdl hW slope_eq_lambda).1
  obtain ⟨tiling_type, coeff_zero_eq_3, hensel_result⟩ := hensel_lifting_filtration.hensel_lemma_witt_main_result p F n
    (𝓜.W.map (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) (truncate_teichmuller n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply truncate_eq_implies_congruent
      change tr (polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) Θ 𝓜.W) = tr 0
      rw [bounded_integral_power_and_root, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) Θ (Polynomial.derivative 𝓜.W)).coeff
            0)
      rw [h0 (bounded_integral_power_and_root Θ _)]
      exact homogeneous_poly_deriv_at_zero.map WittVector.constantCoeff)
  have h_is_unit_eval : IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) (truncate_teichmuller n T) 𝓜.dl) :=
    witt_vector_unit_of_coeff_zero_unit_witt_vector_irreducible_factorization_3 (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have tr_eq_theta : tr tiling_type = tr Θ := equiv_implies_truncate_eq hensel_result
  refine ⟨tiling_type,
      fun f => ↑h_is_unit_eval.unit⁻¹ * polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) tiling_type (𝓜.el f),
    ⟨h_is_unit_eval, by rw [Polynomial.eval_map] at coeff_zero_eq_3; exact coeff_zero_eq_3,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, hensel_result 0 hn, fun f => ?_⟩
  apply truncate_eq_implies_congruent
  apply (hdl.map tr).mul_left_cancel
  have e1 : mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) (truncate_teichmuller n T) 𝓜.dl * (↑h_is_unit_eval.unit⁻¹ *
      polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) tiling_type (𝓜.el f)) =
        polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) tiling_type (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) tiling_type (𝓜.el f)) =
      tr (polynomial_eval_via_hom (witt_vector_map_of_generator c F) T Θ (𝓜.el f)) := by
    rw [map_aeval_eq_aeval, map_aeval_eq_aeval, hT, tr_eq_theta]
  calc tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) T 𝓜.dl) * tr (↑h_is_unit_eval.unit⁻¹ *
        polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) tiling_type (𝓜.el f)) =
        tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) (truncate_teichmuller n T) 𝓜.dl * (↑h_is_unit_eval.unit⁻¹ *
          polynomial_eval_via_hom (witt_vector_map_of_generator c F) (truncate_teichmuller n T) tiling_type (𝓜.el f))) :=
              by rw [← hat, ← map_mul]
    _ = tr (polynomial_eval_via_hom (witt_vector_map_of_generator c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (witt_vector_map_of_generator c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, slope_eq_lambda f]

end weighted_homogenization_evaluation

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition.witt_vector_irreducible_factorization
