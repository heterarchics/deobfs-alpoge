module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section section_name_74
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]

omit hp in
private theorem witt_vector_init_coeff_number_field_approximation_and_witt_vectors (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

private theorem witt_verschiebung_additive (a b : WittVector p R) (n : ℕ) :
    WittVector.verschiebung^[n] (a + b) =
      WittVector.verschiebung^[n] a + WittVector.verschiebung^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private def witt_vector_shift_number_field_approximation_and_witt_vectors (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)

private theorem witt_vector_decomposition_number_field_approximation_and_witt_vectors (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (witt_vector_shift_number_field_approximation_and_witt_vectors n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, witt_vector_shift_number_field_approximation_and_witt_vectors, WittVector.coeff_mk]
  · intro k
    rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem witt_coeff_add_verschiebung (x γ : WittVector p R) (n : ℕ) :
    (x + WittVector.verschiebung^[n] γ).coeff n = x.coeff n + γ.coeff 0 := by
  conv_lhs => rw [witt_vector_decomposition_number_field_approximation_and_witt_vectors x n]
  rw [add_assoc, ← witt_verschiebung_additive, WittVector.coeff_add_of_disjoint]
  · simp only [witt_vector_init_coeff_number_field_approximation_and_witt_vectors, lt_irrefl, ↓reduceIte, zero_add]
    have := WittVector.iterate_verschiebung_coeff (witt_vector_shift_number_field_approximation_and_witt_vectors n x + γ) n 0
    rw [zero_add] at this
    rw [this, WittVector.add_coeff_zero, witt_vector_shift_number_field_approximation_and_witt_vectors, WittVector.coeff_mk, zero_add]
  · intro k
    rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

private theorem witt_coeff_add_init_correction (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = a.coeff n + b.coeff n +
      (WittVector.init n a + WittVector.init n b).coeff n := by
  have hV := witt_verschiebung_additive (witt_vector_shift_number_field_approximation_and_witt_vectors n a) (witt_vector_shift_number_field_approximation_and_witt_vectors n b) n
  have e : a + b = (WittVector.init n a + WittVector.init n b) +
      WittVector.verschiebung^[n] (witt_vector_shift_number_field_approximation_and_witt_vectors n a + witt_vector_shift_number_field_approximation_and_witt_vectors n b) := by
    conv_lhs => rw [witt_vector_decomposition_number_field_approximation_and_witt_vectors a n, witt_vector_decomposition_number_field_approximation_and_witt_vectors b n]
    rw [hV]; ring
  rw [e, witt_coeff_add_verschiebung, WittVector.add_coeff_zero, witt_vector_shift_number_field_approximation_and_witt_vectors, witt_vector_shift_number_field_approximation_and_witt_vectors,
    WittVector.coeff_mk, WittVector.coeff_mk, zero_add]
  ring

private theorem witt_coeff_add_eq_init_succ (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [witt_vector_init_coeff_number_field_approximation_and_witt_vectors, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

private theorem witt_coeff_mul_eq_init_succ (a b : WittVector p R) (n : ℕ) :
    (a * b).coeff n = (WittVector.init (n + 1) a * WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_mul a b (n + 1))
  simp only [witt_vector_init_coeff_number_field_approximation_and_witt_vectors, Nat.lt_succ_self, ↓reduceIte] at h
  exact h

variable [CharP R p]

private theorem witt_coeff_teichmuller_mul (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := witt_vector_decomposition_number_field_approximation_and_witt_vectors g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * witt_vector_shift_number_field_approximation_and_witt_vectors 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (witt_vector_shift_number_field_approximation_and_witt_vectors 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, witt_vector_shift_number_field_approximation_and_witt_vectors,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

end section_name_74

section Weights
variable {p : ℕ} {m : ℕ} {ι S : Type} [CommRing S]

private theorem witt_poly_degree_zero_base (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) : weighted_homogeneous_support_condition p m 0 P :=
  fun _ _ => Nat.zero_le _

private theorem weighted_homogeneous_support_condition.mono {e e' : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (h : e' ≤ e)
    (hP : weighted_homogeneous_support_condition p m e P) : weighted_homogeneous_support_condition p m e' P :=
  fun a ha => h.trans (hP a ha)

private theorem zero_poly_is_in_ideal (e : ℕ) : weighted_homogeneous_support_condition p m e (0 : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) := by
  simp [weighted_homogeneous_support_condition]

private theorem weighted_homogeneous_support_condition.add {e : ℕ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m e P)
    (hQ : weighted_homogeneous_support_condition p m e Q) : weighted_homogeneous_support_condition p m e (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.1 (support_add ha) with h | h
  · exact hP a h
  · exact hQ a h

private theorem weighted_homogeneous_support_condition.mul {e e' : ℕ} {P Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m e P)
    (hQ : weighted_homogeneous_support_condition p m e' Q) : weighted_homogeneous_support_condition p m (e + e') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [map_add]
  exact Nat.add_le_add (hP b hb) (hQ c hc)

private theorem weighted_homogeneous_support_condition.pow {e : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m e P) (n : ℕ) :
    weighted_homogeneous_support_condition p m (n * e) (P ^ n) := by
  induction n with
  | zero => simpa using witt_poly_degree_zero_base (p := p) (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

private theorem weighted_homogeneous_support_condition.le_mul_left_mono {e : ℕ} (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1}
    (hP : weighted_homogeneous_support_condition p m e P) : weighted_homogeneous_support_condition p m e (Q * P) := by
  simpa using (witt_poly_degree_zero_base (p := p) Q).mul hP

private theorem weighted_homogeneous_support_condition.Z_mul_right {e : ℕ} {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (hP : weighted_homogeneous_support_condition p m e P)
    (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) : weighted_homogeneous_support_condition p m e (P * Q) := by
  simpa using hP.mul (witt_poly_degree_zero_base (p := p) Q)

private theorem weierstrass_congruence_sum {α : Type} {e : ℕ} (s : Finset α) (f : α → main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1)
    (h : ∀ i ∈ s, weighted_homogeneous_support_condition p m e (f i)) : weighted_homogeneous_support_condition p m e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_poly_is_in_ideal (p := p) (m := m) (ι := ι) (S := S) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem weierstrass_divisibility_X (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    weighted_homogeneous_support_condition p m (finsupp_p_weight p m v.1.2) (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) := by
  intro a ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [Finsupp.weight_apply]

variable (p m) in
private def scaling : (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) →ₐ[S] Polynomial (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) :=
  aeval fun v => Polynomial.C (X v) * Polynomial.X ^ finsupp_p_weight p m v.1.2

private theorem weighted_eval_monomial (u : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) →₀ ℕ) (a : S) :
    scaling p m (monomial u a) = Polynomial.C (monomial u a) *
      Polynomial.X ^ Finsupp.weight (fun v => finsupp_p_weight p m v.1.2) u := by
  rw [scaling, aeval_monomial, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    Finsupp.weight_apply, Finsupp.sum, map_mul, map_prod, map_pow, smul_eq_mul]
  rw [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 3
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _

private theorem polynomial_coeff_scaling (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) (d : ℕ) :
    (scaling p m P).coeff d = weightedHomogeneousComponent (fun v => finsupp_p_weight p m v.1.2) d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [weighted_eval_monomial, Polynomial.coeff_C_mul_X_pow, weightedHomogeneousComponent_of_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (isWeightedHomogeneous_monomial _ _ _ rfl))]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ, map_add]

private theorem divisibility_iff_X_power_dvd (e : ℕ) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) :
    weighted_homogeneous_support_condition p m e P ↔ (Polynomial.X : Polynomial (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1)) ^ e ∣ scaling p m P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  simp_rw [polynomial_coeff_scaling]
  constructor
  · intro h d hd
    ext a
    rw [coeff_weightedHomogeneousComponent]
    split_ifs with ha
    · by_contra kernel_nonzero
      exact absurd (h a (mem_support_iff.2 (by simpa using kernel_nonzero))) (by omega)
    · simp
  · intro h a ha
    by_contra hlt
    have h0 := congrArg (fun P : main_hypotheses_bundle_automorphic_transfer_framework_2 S (fun _ : ι => m + 1) => P.coeff a) (h _ (Nat.lt_of_not_le hlt))
    simp only [coeff_weightedHomogeneousComponent, ite_true] at h0
    exact (mem_support_iff.1 ha) (by simpa using h0)

end Weights

section Taylor
private theorem eval2_taylor_mod_ideal_sq {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] (f : A →+* B)
    (x δ : ι → B) (I : Ideal B) (hδ : ∀ l, δ l ∈ I) (F : MvPolynomial ι A) :
    eval₂ f (x + δ) F - eval₂ f x F - ∑ l, eval₂ f x (pderiv l F) * δ l ∈ I * I := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have e : eval₂ f (x + δ) (P + Q) - eval₂ f x (P + Q) - ∑ l, eval₂ f x (pderiv l (P + Q)) * δ l
        = (eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l) +
          (eval₂ f (x + δ) Q - eval₂ f x Q - ∑ l, eval₂ f x (pderiv l Q) * δ l) := by
      simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact Ideal.add_mem _ hP hQ
  | mul_X P n hP =>
    set T := eval₂ f (x + δ) P - eval₂ f x P - ∑ l, eval₂ f x (pderiv l P) * δ l with hT
    have hsum : ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
        (∑ l, eval₂ f x (pderiv l P) * δ l) * x n + eval₂ f x P * δ n := by
      have h1 : ∀ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          eval₂ f x (pderiv l P) * δ l * x n +
            eval₂ f x P * (eval₂ f x (pderiv l (X n)) * δ l) := by
        intro l; rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]; ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [pderiv_X_of_ne (Ne.symm hb)]; simp
      · simp
    have e : eval₂ f (x + δ) (P * X n) - eval₂ f x (P * X n) -
        ∑ l, eval₂ f x (pderiv l (P * X n)) * δ l =
          T * x n + (eval₂ f (x + δ) P - eval₂ f x P) * δ n := by
      rw [hsum, hT]; simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hP) (Ideal.mul_mem_mul ?_ (hδ n))
    have hs : ∑ l, eval₂ f x (pderiv l P) * δ l ∈ I :=
      Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hδ l)
    have : eval₂ f (x + δ) P - eval₂ f x P = T + ∑ l, eval₂ f x (pderiv l P) * δ l := by
      rw [hT]; ring
    rw [this]; exact Ideal.add_mem _ (Ideal.mul_le_right hP) hs

end Taylor

section Main

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {S κ : Type} [CommRing S] [CharP S p]

private def weighted_potential_structure (c : ℕ) (h : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)) : Prop :=
  ∀ i, weighted_homogeneous_support_condition p m (c * p ^ i) (h.coeff i)

private theorem witt_divisibility_iff_teichmuller_factorization (c : ℕ) (h : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)) :
    weighted_potential_structure c h ↔ ∃ g, WittVector.map (scaling p m).toRingHom h =
      WittVector.teichmuller p (Polynomial.X ^ c) * g := by
  constructor
  · intro hh
    choose g hg using fun i => (divisibility_iff_X_power_dvd _ _).1 (hh i)
    refine ⟨WittVector.mk p g, ?_⟩
    ext n
    rw [WittVector.map_coeff, witt_coeff_teichmuller_mul, WittVector.coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hg n, pow_mul]
  · rintro ⟨g, hg⟩ i
    rw [divisibility_iff_X_power_dvd]
    have hc := congrArg (fun y => y.coeff i) hg
    simp only [WittVector.map_coeff, witt_coeff_teichmuller_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hc
    rw [hc, ← pow_mul]
    exact dvd_mul_right _ _

private theorem weighted_potential_structure.add {c : ℕ} {a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)} (ha : weighted_potential_structure c a)
    (hb : weighted_potential_structure c b) : weighted_potential_structure c (a + b) := by
  obtain ⟨g, hg⟩ := (witt_divisibility_iff_teichmuller_factorization c a).1 ha
  obtain ⟨g', hg'⟩ := (witt_divisibility_iff_teichmuller_factorization c b).1 hb
  exact (witt_divisibility_iff_teichmuller_factorization c _).2 ⟨g + g', by rw [map_add, hg, hg', mul_add]⟩

private theorem weighted_potential_structure.le_mul_left_mono {c : ℕ} {a : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)} (ha : weighted_potential_structure c a)
    (y : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)) : weighted_potential_structure c (y * a) := by
  obtain ⟨g, hg⟩ := (witt_divisibility_iff_teichmuller_factorization c a).1 ha
  exact (witt_divisibility_iff_teichmuller_factorization c _).2 ⟨WittVector.map (scaling p m).toRingHom y * g, by rw [map_mul, hg]; ring⟩

private theorem weighted_potential_structure.mul {c d : ℕ} {a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)} (ha : weighted_potential_structure c a)
    (hb : weighted_potential_structure d b) : weighted_potential_structure (c + d) (a * b) := by
  obtain ⟨g, hg⟩ := (witt_divisibility_iff_teichmuller_factorization c a).1 ha
  obtain ⟨g', hg'⟩ := (witt_divisibility_iff_teichmuller_factorization d b).1 hb
  refine (witt_divisibility_iff_teichmuller_factorization _ _).2 ⟨g * g', ?_⟩
  rw [map_mul, hg, hg', pow_add, map_mul]
  ring

omit [CharP S p] hp in
private theorem witt_init_preserves_divisibility {c n : ℕ} {x : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)}
    (h : ∀ i < n, weighted_homogeneous_support_condition p m (c * p ^ i) (x.coeff i)) : weighted_potential_structure c (WittVector.init n x) := by
  intro i
  rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
  split_ifs with hi
  · exact h i hi
  · exact zero_poly_is_in_ideal _

omit [CharP S p] hp in
private theorem weight_lower_bound_number_field_approximation_and_witt_vectors {i n : ℕ} (h : i ≤ n) : (m + 1 - n) * p ^ i ≤ finsupp_p_weight p m i := by
  rw [finsupp_p_weight, mul_comm]
  exact Nat.mul_le_mul_left _ (by omega)

omit [CharP S p] hp in
private theorem weight_exact_formula (n : ℕ) : finsupp_p_weight p m n = (m + 1 - n) * p ^ n := by
  rw [finsupp_p_weight, mul_comm]

omit [CharP S p] hp in
private theorem weight_strict_lower_bound {i j : ℕ} (h : i < j) : (m + 2 - j) * p ^ i ≤ finsupp_p_weight p m i :=
  le_trans (Nat.mul_le_mul_right _ (by omega : m + 2 - j ≤ m + 1 - (j - 1)))
    (weight_lower_bound_number_field_approximation_and_witt_vectors (n := j - 1) (by omega))

omit [CharP S p] in
private theorem weight_upper_bound_number_field_approximation_and_witt_vectors {j : ℕ} (hj : j ≤ m) :
    finsupp_p_weight p m j + 1 ≤ (m + 2 - j) * p ^ j := by
  have h1 : m + 2 - j = (m + 1 - j) + 1 := by omega
  have h2 := Nat.one_le_pow j p hp.out.pos
  rw [h1, add_mul, one_mul, finsupp_p_weight, mul_comm]
  omega

omit [CharP S p] in
private theorem witt_coeff_bound {j : ℕ} (hj : j ≤ m) :
    finsupp_p_weight p m j + 1 ≤ ((m + 1 - j) + (m + 1 - j)) * p ^ j :=
  (weight_upper_bound_number_field_approximation_and_witt_vectors hj).trans (Nat.mul_le_mul_right _ (by omega))

variable (p m S κ) in
private def ideal_all_coeffs : Ideal (WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ i, weighted_homogeneous_support_condition p m (finsupp_p_weight p m i) (h.coeff i)}
  add_mem' {a b} ha hb n := by
    rw [witt_coeff_add_eq_init_succ]
    have hs := (witt_init_preserves_divisibility (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (weight_lower_bound_number_field_approximation_and_witt_vectors (n := n) (by omega))).add
      (witt_init_preserves_divisibility (c := m + 1 - n) (n := n + 1) (x := b)
        fun i hi => (hb i).mono (weight_lower_bound_number_field_approximation_and_witt_vectors (n := n) (by omega)))
    exact (hs n).mono (weight_exact_formula n).le
  zero_mem' n := by rw [WittVector.zero_coeff]; exact zero_poly_is_in_ideal _
  smul_mem' y a ha n := by
    rw [smul_eq_mul, witt_coeff_mul_eq_init_succ]
    have hs := (witt_init_preserves_divisibility (c := m + 1 - n) (n := n + 1) (x := a)
      fun i hi => (ha i).mono (weight_lower_bound_number_field_approximation_and_witt_vectors (n := n) (by omega))).le_mul_left_mono
        (WittVector.init (n + 1) y)
    exact (hs n).mono (weight_exact_formula n).le

private theorem mem_ideal_all_coeffs_of_shifted {a : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)}
    (ha : ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1) (a.coeff j)) : a ∈ ideal_all_coeffs p m S κ := by
  intro i
  by_cases hi : i ≤ m
  · exact (ha i hi).mono (Nat.le_succ _)
  · rw [weight_exact_formula, show m + 1 - i = 0 by omega, zero_mul]; exact witt_poly_degree_zero_base _

private theorem init_add_coeff_bound {a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)}
    (ha : a ∈ ideal_all_coeffs p m S κ) (hb : b ∈ ideal_all_coeffs p m S κ) {j : ℕ} (hj : j ≤ m) :
    weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1) ((WittVector.init j a + WittVector.init j b).coeff j) := by
  have hl := fun i (hi : i < j) => weight_strict_lower_bound (p := p) (m := m) hi
  have hs := (witt_init_preserves_divisibility (c := m + 2 - j) (n := j) (x := a) fun i hi => (ha i).mono (hl i hi)).add
    (witt_init_preserves_divisibility fun i hi => (hb i).mono (hl i hi))
  exact (hs j).mono (weight_upper_bound_number_field_approximation_and_witt_vectors hj)

private theorem add_coeff_deviation_bound {a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)}
    (ha : a ∈ ideal_all_coeffs p m S κ) (hb : b ∈ ideal_all_coeffs p m S κ) {j : ℕ} (hj : j ≤ m) :
    weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1) ((a + b).coeff j - (a.coeff j + b.coeff j)) := by
  rw [witt_coeff_add_init_correction, add_sub_cancel_left]
  exact init_add_coeff_bound ha hb hj

variable (p m S κ) in
private def ideal_strict_coeffs : Ideal (WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)) where
  carrier := {h | ∀ j ≤ m, weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1) (h.coeff j)}
  add_mem' {a b} ha hb j hj := by
    rw [witt_coeff_add_init_correction]
    exact ((ha j hj).add (hb j hj)).add (init_add_coeff_bound (mem_ideal_all_coeffs_of_shifted ha) (mem_ideal_all_coeffs_of_shifted hb) hj)
  zero_mem' j _ := by rw [WittVector.zero_coeff]; exact zero_poly_is_in_ideal _
  smul_mem' y a ha j hj := by
    have ha' := mem_ideal_all_coeffs_of_shifted ha
    rw [smul_eq_mul, witt_vector_decomposition_number_field_approximation_and_witt_vectors a j, mul_add, mul_comm y (WittVector.verschiebung^[j] _),
      WittVector.iterate_verschiebung_mul_left, witt_coeff_add_verschiebung, WittVector.mul_coeff_zero]
    have hl := fun i (hi : i < j) => weight_strict_lower_bound (p := p) (m := m) hi
    have hs := (witt_init_preserves_divisibility (c := m + 2 - j) (n := j) (x := a)
      fun i hi => (ha' i).mono (hl i hi)).le_mul_left_mono y
    refine ((hs j).mono (weight_upper_bound_number_field_approximation_and_witt_vectors hj)).add (weighted_homogeneous_support_condition.Z_mul_right ?_ _)
    simpa [witt_vector_shift_number_field_approximation_and_witt_vectors] using ha j hj

private theorem mul_coeff_deviation_bound (A : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1))
    {δ : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)} (hδ : δ ∈ ideal_all_coeffs p m S κ) {j : ℕ} (hj : j ≤ m) :
    weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1) ((A * δ).coeff j - A.coeff 0 ^ p ^ j * δ.coeff j) := by
  have hA : A * δ = WittVector.init 1 A * δ + WittVector.verschiebung^[1] (witt_vector_shift_number_field_approximation_and_witt_vectors 1 A) * δ := by
    rw [← add_mul, ← witt_vector_decomposition_number_field_approximation_and_witt_vectors]
  have hT : WittVector.init 1 A = WittVector.teichmuller p (A.coeff 0) := by
    ext i
    rw [witt_vector_init_coeff_number_field_approximation_and_witt_vectors]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [ite_eq_right_iff.2 (by omega), WittVector.teichmuller_coeff_pos _ _ _ hi]
  have h1 := add_coeff_deviation_bound ((ideal_all_coeffs p m S κ).mul_mem_left (WittVector.init 1 A) hδ)
    ((ideal_all_coeffs p m S κ).mul_mem_left (WittVector.verschiebung^[1] (witt_vector_shift_number_field_approximation_and_witt_vectors 1 A)) hδ) hj
  rw [← hA, hT, witt_coeff_teichmuller_mul] at h1
  have h2 : weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1)
      ((WittVector.verschiebung^[1] (witt_vector_shift_number_field_approximation_and_witt_vectors 1 A) * δ).coeff j) := by
    rw [WittVector.iterate_verschiebung_mul_left]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)]
      exact zero_poly_is_in_ideal _
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, witt_coeff_mul_eq_init_succ]
      have hF : weighted_potential_structure (p * (m + 1 - j'))
          (WittVector.init (j' + 1) (WittVector.frobenius^[1] δ)) := by
        refine witt_init_preserves_divisibility fun i hi => ?_
        rw [WittVector.iterate_frobenius_coeff]
        refine ((hδ i).pow (p ^ 1)).mono ?_
        simp only [weight_exact_formula, pow_one]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      have hs := hF.le_mul_left_mono (WittVector.init (j' + 1) (witt_vector_shift_number_field_approximation_and_witt_vectors 1 A))
      refine (hs j').mono ?_
      have h2 := Nat.one_le_pow (j' + 1) p hp.out.pos
      have h3 : m + 1 - j' = (m + 1 - (j' + 1)) + 1 := by omega
      rw [weight_exact_formula, show p * (m + 1 - j') * p ^ j' = (m + 1 - j') * p ^ (j' + 1) by ring, h3,
        add_mul, one_mul]
      omega
  convert h1.add h2 using 1
  ring

private theorem ideal_all_coeffs_mul_closed {a b : WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1)}
    (ha : a ∈ ideal_all_coeffs p m S κ) (hb : b ∈ ideal_all_coeffs p m S κ) : a * b ∈ ideal_strict_coeffs p m S κ := by
  intro j hj
  rw [witt_coeff_mul_eq_init_succ]
  have hs := (witt_init_preserves_divisibility (c := m + 1 - j) (n := j + 1) (x := a)
      fun i hi => (ha i).mono (weight_lower_bound_number_field_approximation_and_witt_vectors (n := j) (by omega))).mul
    (witt_init_preserves_divisibility (c := m + 1 - j) (n := j + 1) (x := b)
      fun i hi => (hb i).mono (weight_lower_bound_number_field_approximation_and_witt_vectors (n := j) (by omega)))
  exact (hs j).mono (witt_coeff_bound hj)

private theorem finset_sum_coeff_deviation_bound {α : Type} (s : Finset α)
    (u : α → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1))
    (hu : ∀ a, u a ∈ ideal_all_coeffs p m S κ) {j : ℕ} (hj : j ≤ m) :
    weighted_homogeneous_support_condition p m (finsupp_p_weight p m j + 1) ((∑ a ∈ s, u a).coeff j - ∑ a ∈ s, (u a).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_poly_is_in_ideal (p := p) (m := m) (S := S) (ι := κ) _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h := add_coeff_deviation_bound (b := ∑ b ∈ s, u b) (hu a) (Ideal.sum_mem _ fun b _ => hu b) hj
    convert h.add ih using 1
    ring

end Main

theorem main_result_number_field_approximation_and_witt_vectors_4 : wit_jacobian_composition := by
  intro p _ m S ι κ _ _ _ _ x J
  have h_forall_j_lt : ∀ {ι' : Type} (J' : ι' → κ → S) (l : ι') (j : ℕ) (hj : j < m + 1),
      linear_combination_of_evaluations p m J' (X ⟨(l, j), hj⟩) = ∑ k, C (J' l k ^ p ^ j) * X ⟨(k, j), hj⟩ :=
    fun _ _ _ _ => aeval_X _ _
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨l, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    rw [add_sub_cancel_left]
    have hu : ∀ k, WittVector.teichmuller p (C (J l k)) * teichm_ller_lift p (fun _ : κ => m + 1) S k ∈
        ideal_all_coeffs p m S κ := by
      intro k i
      rw [witt_coeff_teichmuller_mul]
      simp only [teichm_ller_lift, WittVector.coeff_mk]
      split_ifs with hi
      · exact weighted_homogeneous_support_condition.le_mul_left_mono _ (weierstrass_divisibility_X (p := p) ⟨(k, i), hi⟩)
      · rw [mul_zero]; exact zero_poly_is_in_ideal _
    have hc : ∀ k, (WittVector.teichmuller p (C (J l k)) * teichm_ller_lift p (fun _ : κ => m + 1) S k).coeff j =
        C (J l k ^ p ^ j) * X ⟨(k, j), hj⟩ := fun k => by
      rw [witt_coeff_teichmuller_mul]; simp [teichm_ller_lift, WittVector.coeff_mk, hjm, map_pow]
    rw [h_forall_j_lt, ← Finset.sum_congr rfl fun k _ => hc k]
    exact finset_sum_coeff_deviation_bound _ _ hu hjm
  · intro x' hx' μ f
    rintro ⟨⟨i, j⟩, hj⟩
    have hjm : j ≤ m := by simp only at hj; omega
    dsimp only
    set δ : ι → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1) := fun l => x' l - WittVector.map C (x l)
    have hδ : ∀ l, δ l ∈ ideal_all_coeffs p m S κ := by
      intro l i'
      by_cases hi : i' < m + 1
      · have h := hx' ⟨(l, i'), hi⟩
        have hL : weighted_homogeneous_support_condition p m (finsupp_p_weight p m i') (linear_combination_of_evaluations p m J (X ⟨(l, i'), hi⟩)) := by
          rw [h_forall_j_lt]
          exact weierstrass_congruence_sum _ _ fun k _ => weighted_homogeneous_support_condition.le_mul_left_mono _ (weierstrass_divisibility_X (p := p) ⟨(k, i'), hi⟩)
        have h2 := (h.mono (Nat.le_succ _)).add hL
        simpa [δ] using h2
      · rw [weight_exact_formula, show m + 1 - i' = 0 by omega, zero_mul]; exact witt_poly_degree_zero_base _
    have x_prime_exists : x' = (fun l => WittVector.map C (x l)) + δ := funext fun l => by simp [δ]
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ G : MvPolynomial ι (WittVector p S),
        eval₂ (WittVector.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1))
          (fun l => WittVector.map C (x l)) G =
          WittVector.map C (eval x G) := fun G => by
      rw [show eval x G = eval₂ (RingHom.id _) x G from rfl, eval₂_comp_left]
      simp [Function.comp_def]
    have hT := eval2_taylor_mod_ideal_sq (WittVector.map C) (fun l => WittVector.map C (x l)) δ
      (ideal_all_coeffs p m S κ) hδ (f i)
    rw [← x_prime_exists] at hT
    simp only [homogeneous_form_eval_diophantine_approximation_main_2] at hT
    have iterated_tower_bounds_3 := Ideal.mul_le.2 (fun a ha b hb => ideal_all_coeffs_mul_closed ha hb) hT
    set A : ι → WittVector p (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1) :=
      fun l => WittVector.map C (eval x (pderiv l (f i))) with ha_def_2
    set E := eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) - ∑ l, A l * δ l
      with h_e_def_2
    have h_intro_16 : ∑ l, A l * δ l ∈ ideal_all_coeffs p m S κ :=
      Ideal.sum_mem _ fun l _ => (ideal_all_coeffs p m S κ).mul_mem_left _ (hδ l)
    have n1 := add_coeff_deviation_bound h_intro_16 (mem_ideal_all_coeffs_of_shifted iterated_tower_bounds_3) hjm
    have shift_two := iterated_tower_bounds_3 j hjm
    have degree_triple := finset_sum_coeff_deviation_bound Finset.univ (fun l => A l * δ l)
      (fun l => (ideal_all_coeffs p m S κ).mul_mem_left _ (hδ l)) hjm
    have square_cubic_bound := fun l => mul_coeff_deviation_bound (A l) (hδ l) hjm
    have triple_product_cubic_bound := fun l => weighted_homogeneous_support_condition.le_mul_left_mono ((A l).coeff 0 ^ p ^ j) (hx' ⟨(l, j), hj⟩)
    have hfin :
        linear_combination_of_evaluations p m (fun i k => ∑ l, (eval x (pderiv l (f i))).coeff 0 * J l k) (X ⟨(i, j), hj⟩) =
        ∑ l, (A l).coeff 0 ^ p ^ j * linear_combination_of_evaluations p m J (X ⟨(l, j), hj⟩) := by
      rw [h_forall_j_lt]
      simp only [h_forall_j_lt, ha_def_2, WittVector.map_coeff]
      simp_rw [sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [map_mul, map_pow]; ring
    have hD : eval₂ (WittVector.map C) x' (f i) - WittVector.map C (eval x (f i)) =
        ∑ l, A l * δ l + E := by rw [h_e_def_2]; ring
    rw [hD, hfin]
    convert (((n1.add shift_two).add degree_triple).add (weierstrass_congruence_sum Finset.univ _ fun l _ => square_cubic_bound l)).add
      (weierstrass_congruence_sum Finset.univ _ fun l _ => triple_product_cubic_bound l) using 1
    simp only [mul_sub, Finset.sum_sub_distrib, δ]; ring

end bounded_height_framework.V.four_distinct_indices
