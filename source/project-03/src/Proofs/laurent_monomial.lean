module
public import Proofs.nakayama_differential_complex

@[expose] public section

noncomputable section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex

variable {ι B : Type*} [CommRing B]

private def add_monoid_algebra_indicator_element [DecidableEq ι] (J : Finset ι) (z : ℤ) : add_monoid_algebra_int_indexed ι B :=
  AddMonoidAlgebra.single (fun i => if i ∈ J then z else 0) 1

private theorem indicator_element_multiplication [DecidableEq ι] (J : Finset ι) (a b : ℤ) :
    (add_monoid_algebra_indicator_element J a : add_monoid_algebra_int_indexed ι B) * add_monoid_algebra_indicator_element J b = add_monoid_algebra_indicator_element J (a + b) := by
  rw [add_monoid_algebra_indicator_element, add_monoid_algebra_indicator_element, AddMonoidAlgebra.single_mul_single, mul_one, add_monoid_algebra_indicator_element]
  congr 1
  funext i
  split_ifs <;> simp_all

private theorem indicator_element_zero_is_one [DecidableEq ι] (J : Finset ι) :
    (add_monoid_algebra_indicator_element J 0 : add_monoid_algebra_int_indexed ι B) = 1 := by
  rw [add_monoid_algebra_indicator_element, AddMonoidAlgebra.one_def]
  congr 1
  funext i
  simp

private theorem unit_monomial_empty [DecidableEq ι] (z : ℤ) :
    (add_monoid_algebra_indicator_element ∅ z : add_monoid_algebra_int_indexed ι B) = 1 := by
  rw [add_monoid_algebra_indicator_element, AddMonoidAlgebra.one_def]
  congr 1

private theorem monomial_neg_inverse [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (g : add_monoid_algebra_int_indexed ι B) : add_monoid_algebra_indicator_element J (-z) * (add_monoid_algebra_indicator_element J z * g) = g := by
  rw [← mul_assoc, indicator_element_multiplication, neg_add_cancel, indicator_element_zero_is_one, one_mul]

private theorem monomial_singleton_split [DecidableEq ι] {J : Finset ι} {j : ι} (hj : j ∈ J)
    (z : ℤ) : (add_monoid_algebra_indicator_element J z : add_monoid_algebra_int_indexed ι B) = add_monoid_algebra_indicator_element {j} z * add_monoid_algebra_indicator_element (J.erase j) z := by
  rw [add_monoid_algebra_indicator_element, add_monoid_algebra_indicator_element, add_monoid_algebra_indicator_element, AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    simp [hj]
  · simp [h]

private theorem to_laurent_X_pow [DecidableEq ι] (i : ι) (n : ℕ) :
    mv_polynomial_to_add_monoid_algebra_hom ι B (X i ^ n) = add_monoid_algebra_indicator_element {i} n := by
  rw [map_pow, add_monoid_algebra_indicator_element]
  simp only [mv_polynomial_to_add_monoid_algebra_hom, X, AddMonoidAlgebra.mapDomainRingHom_apply]
  erw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_pow]
  congr 1
  · funext k
    by_cases h : k = i <;> simp [finsupp_to_int_function_hom, h]
  · simp

private theorem to_laurent_prod_X_pow [DecidableEq ι] (J : Finset ι) (n : ℕ) :
    mv_polynomial_to_add_monoid_algebra_hom ι B (∏ i ∈ J, X i ^ n) = add_monoid_algebra_indicator_element J n := by
  induction J using Finset.induction_on with
  | empty => simp [unit_monomial_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, ih, to_laurent_X_pow,
      monomial_singleton_split (Finset.mem_insert_self a s), Finset.erase_insert ha]

private theorem finsupp_to_laurent_injective : Function.Injective (finsupp_to_int_function_hom ι) :=
  fun _ _ h => Finsupp.ext fun i => by simpa [finsupp_to_int_function_hom] using congrFun h i

private theorem to_laurent_injective : Function.Injective (mv_polynomial_to_add_monoid_algebra_hom ι B) :=
  AddMonoidAlgebra.mapDomain_injective finsupp_to_laurent_injective

private theorem to_laurent_coeff (p : MvPolynomial ι B) (d : ι →₀ ℕ) :
    (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff (finsupp_to_int_function_hom ι d) = p.coeff d :=
  Finsupp.mapDomain_apply_of_injective finsupp_to_laurent_injective _ _

private theorem laurent_coeff_support_preimage {p : MvPolynomial ι B} {a : ι → ℤ}
    (ha : a ∈ (mv_polynomial_to_add_monoid_algebra_hom ι B p).coeff.support) :
    ∃ d ∈ p.support, finsupp_to_int_function_hom ι d = a := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support ha)

private theorem nonneg_laurent_is_polynomial [Finite ι] (f : add_monoid_algebra_int_indexed ι B)
    (hf : ∀ a ∈ f.coeff.support, ∀ i, 0 ≤ a i) : ∃ p, mv_polynomial_to_add_monoid_algebra_hom ι B p = f := by
  refine ⟨AddMonoidAlgebra.comapDomain _ finsupp_to_laurent_injective f,
    AddMonoidAlgebra.mapDomain_comapDomain (fun a ha => ?_) _⟩
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => (a i).toNat, funext fun i => ?_⟩
  simp [finsupp_to_int_function_hom, hf a ha i]

private theorem single_mul_coeff_support {b a : ι → ℤ} {f : add_monoid_algebra_int_indexed ι B}
    (ha : a ∈ (AddMonoidAlgebra.single b 1 * f).coeff.support) : -b + a ∈ f.coeff.support := by
  simpa [Finsupp.mem_support_iff] using ha

private theorem monomial_times_embedded_degree_bound [DecidableEq ι] (J : Finset ι) (z : ℤ)
    (p : MvPolynomial ι B) : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (add_monoid_algebra_indicator_element J z * mv_polynomial_to_add_monoid_algebra_hom ι B p) := fun a ha i hi => by
  obtain ⟨d, -, hd⟩ := laurent_coeff_support_preimage (single_mul_coeff_support ha)
  have := congrFun hd i
  simp only [finsupp_to_int_function_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.neg_apply, hi,
    ↓reduceIte, neg_zero, zero_add] at this
  omega

private theorem graded_shift_by_monomial [Fintype ι] [DecidableEq ι] {d : ℤ}
    {g : add_monoid_algebra_int_indexed ι B} (hg : coeff_support_sum_eq d g) (J : Finset ι) (z : ℤ) :
    coeff_support_sum_eq (d + z * J.card) (add_monoid_algebra_indicator_element J z * g) := fun a ha => by
  have := hg _ (single_mul_coeff_support ha)
  have hs : ∑ i, (if i ∈ J then z else 0) = z * J.card := by
    simp [Finset.sum_ite_mem, mul_comm]
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib] at this
  linarith

private theorem homogeneous_implies_graded [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) : coeff_support_sum_eq n (mv_polynomial_to_add_monoid_algebra_hom ι B p) := fun a ha => by
  obtain ⟨d, hd, rfl⟩ := laurent_coeff_support_preimage ha
  have h := hp (Finsupp.mem_support_iff.1 hd)
  change Finsupp.weight (fun _ => 1) d = n at h
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at h
  simp only [finsupp_to_int_function_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast h

private theorem graded_embedded_is_homogeneous [Fintype ι] {p : MvPolynomial ι B}
    {n : ℕ} (h : coeff_support_sum_eq n (mv_polynomial_to_add_monoid_algebra_hom ι B p)) : p ∈ homogeneousSubmodule ι B n := by
  rw [mem_homogeneousSubmodule]
  intro d hd
  have h' := h _ (by rwa [Finsupp.mem_support_iff, to_laurent_coeff])
  change Finsupp.weight (fun _ => 1) d = n
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  simp only [finsupp_to_int_function_hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h'
  exact_mod_cast h'

private theorem eventually_monomial_times_graded [Finite ι] [DecidableEq ι] {K : Finset ι}
    {g : add_monoid_algebra_int_indexed ι B} (hg : renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 K g) :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → ∃ r, mv_polynomial_to_add_monoid_algebra_hom ι B r = add_monoid_algebra_indicator_element K n * g := by
  have := Fintype.ofFinite ι
  refine ⟨g.coeff.support.sup fun a => Finset.univ.sup fun i => (-a i).toNat,
    fun n hn => nonneg_laurent_is_polynomial _ fun a ha i => ?_⟩
  have ha' := single_mul_coeff_support ha
  have h1 := (Finset.le_sup
    (f := fun i => (-(-(fun i => if i ∈ K then (n : ℤ) else 0) + a) i).toNat)
    (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun a : ι → ℤ => Finset.univ.sup fun i => (-a i).toNat) ha')
  by_cases hi : i ∈ K
  · simp only [Pi.add_apply, Pi.neg_apply, hi, ↓reduceIte] at h1
    omega
  · have := hg _ ha' i hi
    simpa [hi] using this

private theorem le_double_sum_of_term {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℕ) (a : α) (b : β) :
    F a b ≤ ∑ a, ∑ b, F a b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, F a b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

private theorem mulLeft_product_pow_quotient [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (I : Finset ι)
    (n : ℕ) (v : MvPolynomial ι B ⧸ 𝔞) :
    (ordered_product_endomorphism (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) I ^ n) v =
      Ideal.Quotient.mk 𝔞 (∏ i ∈ I, X i ^ n) * v := by
  have hlist : ∀ l : List ι,
      (l.map fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))).prod =
        LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (l.map X).prod) := by
    intro l
    induction l with
    | nil => simp [LinearMap.mulLeft_one]; rfl
    | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]
  have map_prod_eq_finprod : ((I.sort (· ≤ ·)).map X).prod = ∏ i ∈ I, (X i : MvPolynomial ι B) := by
    rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq I (r := (· ≤ ·)), Multiset.map_coe,
      Multiset.prod_coe]
  rw [ordered_product_endomorphism, hlist, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← map_pow, map_prod_eq_finprod,
    Finset.prod_pow]

private theorem alternating_sum_mulLeft_quotient [LinearOrder ι] (𝔞 : Ideal (MvPolynomial ι B)) (N : ℕ)
    (r : Finset ι → MvPolynomial ι B) (J : Finset ι) :
    alternating_sum_operator (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N
        (fun K => Ideal.Quotient.mk 𝔞 (r K)) J =
      Ideal.Quotient.mk 𝔞
        (∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * r (J.erase j))) := by
  simp [alternating_sum_operator, LinearMap.pow_mulLeft, map_sum]

private theorem finset_alternating_expansion [LinearOrder ι] (g : Finset ι → add_monoid_algebra_int_indexed ι B)
    (J : Finset ι) (z : ℤ) :
    add_monoid_algebra_indicator_element J z * alternating_sum_over_subsets g J = ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card •
      (add_monoid_algebra_indicator_element {j} z * (add_monoid_algebra_indicator_element (J.erase j) z * g (J.erase j))) := by
  rw [alternating_sum_over_subsets, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, monomial_singleton_split hj, mul_assoc]

theorem complex_to_nakayama_step_graded_flatness_complex_3 : complex_to_nakayama_step_graded_flatness_complex_2.{u} := by
  intro ι B _ _ _ C 𝔞 hrank gaussian_transformations hpres q m hex N c hc h_bound_103
  set L := mv_polynomial_to_add_monoid_algebra_hom ι B
  set k₀ : Fin (C.rank 0) := ⟨0, by omega⟩
  have hlift : ∀ I : Finset ι, ∃ p : MvPolynomial ι B, p ∈ homogeneousSubmodule ι B (m + q * N) ∧
      (I.card = q → Ideal.Quotient.mk 𝔞 p = c I) ∧ (I.card ≠ q → p = 0) := by
    intro I
    by_cases hI : I.card = q
    · obtain ⟨⟨p, hp⟩, hpc⟩ := LinearMap.mem_range.1 (hc I hI)
      exact ⟨p, hp, fun _ => hpc, fun h => (h hI).elim⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hI h).elim, fun _ => rfl⟩
  choose P hp_bound hPc hP0 using hlift
  set g : Finset ι → MvPolynomial ι B := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * P (J.erase j))
  have hg0 : ∀ J : Finset ι, J.card ≠ q + 1 → g J = 0 := fun J left_kernel_of_one_minus_eps =>
    Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [hP0 _ (by rw [Finset.card_erase_of_mem hj]; omega), mul_zero, smul_zero]
  have h_finset_poly_bound : ∀ J : Finset ι, ∃ (M : ℕ) (U : Fin (C.rank 1) → MvPolynomial ι B),
      (J.card ≠ q + 1 → U = 0) ∧ (C.diff 0).mulVec U = fun _ => (∏ i ∈ J, X i ^ M) * g J := by
    intro J
    by_cases left_kernel_of_one_minus_eps : J.card = q + 1
    · obtain ⟨M, hM⟩ := h_bound_103 J left_kernel_of_one_minus_eps
      have hk : alternating_sum_operator (fun c => LinearMap.mulLeft B (Ideal.Quotient.mk 𝔞 (X c))) N c J =
          Ideal.Quotient.mk 𝔞 (g J) := by
        rw [← alternating_sum_mulLeft_quotient]
        refine Finset.sum_congr rfl fun j hj => ?_
        dsimp only
        rw [hPc _ (by rw [Finset.card_erase_of_mem hj, left_kernel_of_one_minus_eps]; rfl)]
      have hmem : (∏ i ∈ J, X i ^ M) * g J ∈ 𝔞 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← mulLeft_product_pow_quotient, ← hk, hM]
      obtain ⟨U, hU⟩ := (hpres fun _ => (∏ i ∈ J, X i ^ M) * g J).2 fun _ => hmem
      exact ⟨M, U, fun h => (h left_kernel_of_one_minus_eps).elim, hU⟩
    · exact ⟨0, 0, fun _ => rfl, by rw [Matrix.mulVec_zero, hg0 J left_kernel_of_one_minus_eps, mul_zero]; rfl⟩
  choose M U h_bound_42 hU using h_finset_poly_bound
  set c' : Finset ι → Fin (C.rank 0) → add_monoid_algebra_int_indexed ι B := fun I _ => add_monoid_algebra_indicator_element I (-N) * L (P I)
  set e : Finset ι → Fin (C.rank 1) → add_monoid_algebra_int_indexed ι B :=
    fun J => (add_monoid_algebra_indicator_element J (-(N + M J : ℤ)) : add_monoid_algebra_int_indexed ι B) • (L ∘ U J)
  have hc' : uniform_card_and_degree q c' :=
    ⟨fun I hI => by_contra fun h => hI (funext fun _ => by simp [c', hP0 I h]),
      fun I _ => monomial_times_embedded_degree_bound _ _ _⟩
  have h_degree_shift : degree_shifted_by_twist (C.twist_shift 0 m) c' := fun I k => by
    by_cases hI : I.card = q
    · have := graded_shift_by_monomial
        (homogeneous_implies_graded ((mem_homogeneousSubmodule _ _).1 (hp_bound I))) I (-N)
      convert this using 1
      simp [graded_complex.twist_shift, gaussian_transformations, hI]
      ring
    · simp [c', hP0 I hI, coeff_support_sum_eq]
  have he : uniform_card_and_degree (q + 1) e :=
    ⟨fun J left_kernel_of_one_minus_eps => by_contra fun h => left_kernel_of_one_minus_eps (funext fun l => by simp [e, h_bound_42 J h]),
      fun J l => show renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (add_monoid_algebra_indicator_element J _ * L (U J l)) from monomial_times_embedded_degree_bound _ _ _⟩
  have h_indicator_sum : ∀ J, add_monoid_algebra_indicator_element J N * alternating_sum_over_subsets (fun I => add_monoid_algebra_indicator_element I (-N) * L (P I)) J = L (g J) := by
    intro J
    rw [finset_alternating_expansion]
    simp only [g, map_sum, map_zsmul, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [to_laurent_X_pow, ← mul_assoc (add_monoid_algebra_indicator_element (J.erase j) _), indicator_element_multiplication,
      add_neg_cancel, indicator_element_zero_is_one, one_mul]
  have hcd : alternating_sum_over_subsets c' = C.apply_diff_matrix 0 e := by
    funext J k
    have h1 : alternating_sum_over_subsets c' J k = alternating_sum_over_subsets (fun I => add_monoid_algebra_indicator_element I (-N) * L (P I)) J := by
      simp [alternating_sum_over_subsets, c', Finset.sum_apply]
    rw [h1, ← monomial_neg_inverse J N (alternating_sum_over_subsets _ J), h_indicator_sum, apply_diff_matrix, Matrix.mulVec_smul,
      Pi.smul_apply, smul_eq_mul, ← RingHom.map_mulVec, hU, map_mul, to_laurent_prod_X_pow,
      ← mul_assoc, indicator_element_multiplication]
    congr 3
    ring
  obtain ⟨b', f, hb', term_fytrqu, hf, -, hcf⟩ := hex c' e hc' h_degree_shift he hcd
  choose frobenius_element h_sc_reaches using fun K l => eventually_monomial_times_graded (hb'.atom_in_empty_support K l)
  choose Nf nf_exists using fun K l => eventually_monomial_times_graded (hf.atom_in_empty_support K l)
  set N' := ∑ K, ∑ l, frobenius_element K l + ∑ K, ∑ l, Nf K l
  choose r hr using fun K l => h_sc_reaches K l (N + N') (by have := le_double_sum_of_term frobenius_element K l; omega)
  choose s hs using fun K l => nf_exists K l (N + N') (by have := le_double_sum_of_term Nf K l; omega)
  refine ⟨N', fun K => Ideal.Quotient.mk 𝔞 (r K k₀), fun K _ => ?_, fun I hI => ?_⟩
  · refine LinearMap.mem_range.2 ⟨⟨r K k₀, graded_embedded_is_homogeneous ?_⟩, rfl⟩
    rw [hr]
    convert graded_shift_by_monomial (term_fytrqu K k₀) K (N + N' : ℕ) using 1
    simp [graded_complex.twist_shift, gaussian_transformations]
    ring
  ·
    have key : L ((∏ i ∈ I, X i ^ N') * P I) = L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
        (X j ^ (N + N') * r (I.erase j) k₀) + (C.diff 0).mulVec (s I) k₀) := by
      have h := congrArg (add_monoid_algebra_indicator_element I (N + N' : ℕ) * ·) (congrFun (congrFun hcf I) k₀)
      simp only [Pi.add_apply, mul_add] at h
      have h_indicator_mul_eq : add_monoid_algebra_indicator_element I (N + N' : ℕ) * c' I k₀ = L ((∏ i ∈ I, X i ^ N') * P I) := by
        rw [map_mul, to_laurent_prod_X_pow, ← mul_assoc, indicator_element_multiplication]
        congr 2
        push_cast
        ring
      have indicator_mul_alt_sum : add_monoid_algebra_indicator_element I (N + N' : ℕ) * alternating_sum_over_subsets b' I k₀ =
          L (∑ j ∈ I, (-1 : ℤ) ^ (I.filter (· < j)).card •
            (X j ^ (N + N') * r (I.erase j) k₀)) := by
        have : alternating_sum_over_subsets b' I k₀ = alternating_sum_over_subsets (fun K => b' K k₀) I := by
          simp [alternating_sum_over_subsets, Finset.sum_apply]
        rw [this, finset_alternating_expansion, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, map_mul, to_laurent_X_pow, hr]
      have hfI : add_monoid_algebra_indicator_element I (N + N' : ℕ) * C.apply_diff_matrix 0 f I k₀ =
          L ((C.diff 0).mulVec (s I) k₀) := by
        have : (add_monoid_algebra_indicator_element I (N + N' : ℕ) : add_monoid_algebra_int_indexed ι B) • f I = L ∘ s I :=
          funext fun l => (hs I l).symm
        rw [apply_diff_matrix, ← smul_eq_mul, ← Pi.smul_apply, ← Matrix.mulVec_smul, this,
          ← RingHom.map_mulVec]
      rw [map_add, ← h_indicator_mul_eq, ← indicator_mul_alt_sum, ← hfI, h]
    have coefficients_realizable_as_mvpolynomials := to_laurent_injective key
    rw [mulLeft_product_pow_quotient, ← hPc I hI, ← map_mul, alternating_sum_mulLeft_quotient, coefficients_realizable_as_mvpolynomials, map_add, add_eq_left.2]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hpres _).1 ⟨s I, rfl⟩ k₀

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
