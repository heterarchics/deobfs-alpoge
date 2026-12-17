module
public import Proofs.substitution_finite_cover

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.bounded_model_framework MvPolynomial
namespace parametric_polynomial_construction

section Multivariate
variable {γ ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

def fin_indexed_finsupp_sum (γ : Type) (a : ι → Fin (b + 1)) : γ ⊕ ι →₀ ℕ := ∑ i, Finsupp.single (.inr i) (a i : ℕ)

omit [DecidableEq ι] in
theorem eval_inr_right_component (a : ι → Fin (b + 1)) (j : ι) : fin_indexed_finsupp_sum γ a (.inr j) = a j := by
  classical
  simp [fin_indexed_finsupp_sum, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem monomial_as_product_X (a : ι → Fin (b + 1)) :
    (monomial (fin_indexed_finsupp_sum γ a) 1 : MvPolynomial (γ ⊕ ι) ℤ) = ∏ i, X (.inr i) ^ (a i : ℕ) := by
  rw [fin_indexed_finsupp_sum, monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial.symm

def param_poly_sum (e : (ι → Fin (b + 1)) → γ) : MvPolynomial (γ ⊕ ι) ℤ :=
  ∑ a, X (.inl (e a)) * ∏ i, X (.inr i) ^ (a i : ℕ)

theorem support_card_bound_parametric_polynomial_construction_2 {σ α : Type} [Fintype α] (m : α → σ →₀ ℕ) :
    mv_polynomial_coefficient_sum_abs (∑ a, monomial (m a) (1 : ℤ)) ≤ Fintype.card α := by
  classical
  calc mv_polynomial_coefficient_sum_abs (∑ a, monomial (m a) (1 : ℤ))
      = ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, ∑ a, if m a = v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [coeff_sum]
        simp [coeff_monomial]
    _ = ∑ a, ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, if m a = v then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = Fintype.card α := by simp

theorem param_poly_height_bound {n : ℕ} (hn : Fintype.card ι ≤ n) (e : (ι → Fin (b + 1)) → γ) :
    main_estimates_and_descent (n * b + 1) (param_poly_sum e) := by
  constructor
  · refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h : (∏ i, X (.inr i) ^ (a i : ℕ) : MvPolynomial (γ ⊕ ι) ℤ).totalDegree ≤ n * b := by
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans ?_)
      · rw [totalDegree_X_pow]
        exact Nat.lt_succ_iff.1 (a i).2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right b hn
    rw [totalDegree_X]
    omega
  · have h : param_poly_sum e = ∑ a, monomial (Finsupp.single (.inl (e a)) 1 + fin_indexed_finsupp_sum γ a) (1 : ℤ) :=
      Finset.sum_congr rfl fun a _ => by rw [monomial_single_add, pow_one, monomial_as_product_X]
    rw [h]
    refine (support_card_bound_parametric_polynomial_construction_2 _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (b + 1) ^ Fintype.card ι ≤ (2 ^ b) ^ n :=
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))) _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos b) hn)
      _ ≤ 2 ^ (n * b + 1) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)

theorem coeff_recovery (e : (ι → Fin (b + 1)) → γ) {c : γ → ℤ} {P : MvPolynomial (Empty ⊕ ι) ℤ}
    (hP : P.totalDegree ≤ b) (hc : ∀ a, c (e a) = P.coeff (fin_indexed_finsupp_sum Empty a)) :
    eval2_hom_substitution c (param_poly_sum e) = P := by
  classical
  have inj : Function.Injective (fin_indexed_finsupp_sum Empty : (ι → Fin (b + 1)) → _) := fun a a' h =>
    funext fun j => Fin.ext (by rw [← eval_inr_right_component (γ := Empty) a j, h, eval_inr_right_component])
  have sub : P.support ⊆ Finset.univ.image (fin_indexed_finsupp_sum Empty : (ι → Fin (b + 1)) → _) := fun v boolean_component_weight => by
    refine Finset.mem_image.2 ⟨fun j => ⟨v (.inr j), Nat.lt_succ_of_le
      (((monomial_le_degreeOf _ boolean_component_weight).trans (degreeOf_le_totalDegree _ _)).trans hP)⟩, Finset.mem_univ _, ?_⟩
    ext (x | j)
    · exact x.elim
    · exact eval_inr_right_component _ j
  calc eval2_hom_substitution c (param_poly_sum e)
      = ∑ a : ι → Fin (b + 1), monomial (fin_indexed_finsupp_sum Empty a) (P.coeff (fin_indexed_finsupp_sum Empty a)) := by
        rw [param_poly_sum, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hc, ← mul_one (c (e a)), ← C_mul_monomial, monomial_as_product_X]
        simp [eval2_hom_substitution]
    _ = ∑ v ∈ Finset.univ.image (fin_indexed_finsupp_sum Empty : (ι → Fin (b + 1)) → _), monomial v (P.coeff v) :=
        (Finset.sum_image (f := fun v => monomial v (P.coeff v)) inj.injOn).symm
    _ = ∑ v ∈ P.support, monomial v (P.coeff v) :=
        (Finset.sum_subset sub fun v _ boolean_component_weight => by rw [notMem_support_iff.1 boolean_component_weight, map_zero]).symm
    _ = P := support_sum_monomial_coeff P

end Multivariate

theorem coeff_natAbs_bound {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : choice_admissibility X b P) (v : σ →₀ ℕ) :
    (P.coeff v).natAbs ≤ X ^ b := by
  by_cases boolean_component_weight : v ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) boolean_component_weight).trans h.2
  · rw [notMem_support_iff.1 boolean_component_weight]
    exact Nat.zero_le _

section Univariate
variable {R S : Type} [CommRing R] [CommRing S]

def partial_sum_polynomial_parametric_polynomial_construction_2 (g : ℕ → R) (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, Polynomial.C (g k) * Polynomial.X ^ k

theorem partial_sum_coeff (g : ℕ → R) (n k : ℕ) : (partial_sum_polynomial_parametric_polynomial_construction_2 g n).coeff k = if k < n then g k else 0 := by
  simp only [partial_sum_polynomial_parametric_polynomial_construction_2, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem monic_X_pow_plus_partial_sum (g : ℕ → R) (n : ℕ) : (Polynomial.X ^ n + partial_sum_polynomial_parametric_polynomial_construction_2 g n).Monic :=
  Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [partial_sum_coeff, if_neg (not_lt.2 hm)])

theorem partial_sum_map_ring_hom (f : R →+* S) {g : ℕ → R} {g' : ℕ → S} {n : ℕ} (h : ∀ k < n, f (g k) = g' k) :
    (partial_sum_polynomial_parametric_polynomial_construction_2 g n).map f = partial_sum_polynomial_parametric_polynomial_construction_2 g' n := by
  ext k
  rw [Polynomial.coeff_map, partial_sum_coeff, partial_sum_coeff]
  split_ifs with hk
  · exact h k hk
  · exact map_zero f

variable {σ : Type} {g : ℕ → MvPolynomial σ ℤ} {n m : ℕ}

theorem height_bound_partial_sum_succ (hg : ∀ k, main_estimates_and_descent m (g k)) (h : n ≤ m) : poly_of_mv_poly_bounded_bounded_model_framework m (partial_sum_polynomial_parametric_polynomial_construction_2 g (n + 1)) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩
  · rw [partial_sum_coeff, if_neg (by omega)]
  · rw [partial_sum_coeff]
    split_ifs
    · exact hg k
    · exact ⟨by simp, by simp⟩

theorem height_bound_monic_partial_sum (hg : ∀ k, main_estimates_and_descent m (g k)) (h : n ≤ m) :
    poly_of_mv_poly_bounded_bounded_model_framework m (Polynomial.X ^ n + partial_sum_polynomial_parametric_polynomial_construction_2 g n) := by
  have e : Polynomial.X ^ n + partial_sum_polynomial_parametric_polynomial_construction_2 g n = partial_sum_polynomial_parametric_polynomial_construction_2 (fun k => if k < n then g k else 1) (n + 1) := by
    ext1 k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, partial_sum_coeff, partial_sum_coeff]
    split_ifs <;> first | omega | simp
  rw [e]
  refine height_bound_partial_sum_succ (fun k => ?_) h
  change main_estimates_and_descent m (if k < n then g k else 1)
  split_ifs
  · exact hg k
  · have one : mv_polynomial_coefficient_sum_abs (∑ _a : Unit, monomial (0 : σ →₀ ℕ) (1 : ℤ)) ≤ Fintype.card Unit :=
      support_card_bound_parametric_polynomial_construction_2 fun _ => 0
    rw [Fintype.sum_unique, Fintype.card_unit, ← C_apply, C_1] at one
    exact ⟨by simp, one.trans Nat.one_le_two_pow⟩

end Univariate

structure tree_structure_parametric_polynomial_construction_2 (Φ B : Type) (s b : ℕ) where
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  pos : B → Fin s
  u : B → Φ
  u' : B → Φ
  lattice_elem_from_scalars : B → Φ
  rk : B → Fin (s + 1)
  coefficient_index : Fin (b + 1)
  coeff_index_map : Φ → Fin (b + 1)
  adjoin_single_finite_dim_le_degree : (rk root : ℕ) = 0
  step : ∀ β ≠ root, (rk (par β) : ℕ) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

variable {Φ B : Type} {s b : ℕ}

theorem tree_structure_finite [Finite Φ] [Finite B] : Finite (tree_structure_parametric_polynomial_construction_2 Φ B s b) := by
  refine Finite.of_injective
    (fun σ => (σ.inv, σ.fr, σ.root, σ.par, σ.pos, σ.u, σ.u', σ.lattice_elem_from_scalars, σ.rk, σ.coefficient_index, σ.coeff_index_map)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

def param_poly_with_seed (B : Type) (s b : ℕ) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MvPolynomial (index_type_for_finite_construction Φ B s b ⊕ Fin s) ℤ :=
  param_poly_sum fun a => .inl (j, ⟨k % (b + 1), Nat.mod_lt k b.succ_pos⟩, a)

def tree_structure_parametric_polynomial_construction_2.make_instance (σ : tree_structure_parametric_polynomial_construction_2 Φ B s b) : auxiliary_structure_system_frame (index_type_for_finite_construction Φ B s b) s Φ B where
  dl := param_poly_with_seed B s b (.inl false) 0
  W := Polynomial.X ^ (σ.coefficient_index : ℕ) + partial_sum_polynomial_parametric_polynomial_construction_2 (param_poly_with_seed B s b (.inl true)) σ.coefficient_index
  el f := partial_sum_polynomial_parametric_polynomial_construction_2 (param_poly_with_seed B s b (.inr (f, false))) (b + 1)
  mp f := Polynomial.X ^ (σ.coeff_index_map f : ℕ) + partial_sum_polynomial_parametric_polynomial_construction_2 (param_poly_with_seed B s b (.inr (f, true))) (σ.coeff_index_map f)
  inv := σ.inv
  fr := σ.fr
  root := σ.root
  par := σ.par
  rk β := σ.rk β
  pos := σ.pos
  P β := param_poly_sum fun a => .inr (β, a)
  u := σ.u
  u' := σ.u'
  lattice_elem_from_scalars := σ.lattice_elem_from_scalars
  monic := ⟨monic_X_pow_plus_partial_sum _ _, fun _ => monic_X_pow_plus_partial_sum _ _⟩
  relfinrank_le_poly_degree β := Nat.lt_succ_iff.1 (σ.rk β).2
  adjoin_single_finite_dim_le_degree := σ.adjoin_single_finite_dim_le_degree
  step := σ.step

theorem tree_structure_parametric_polynomial_construction_2.extended_structure_satisfies_bound (σ : tree_structure_parametric_polynomial_construction_2 Φ B s b) : model_bounded_at_level ((s + 1) * b + 1) σ.make_instance := by
  have coeff : ∀ j k, main_estimates_and_descent ((s + 1) * b + 1) (param_poly_with_seed (Φ := Φ) B s b j k) := fun j k =>
    param_poly_height_bound (by simp) _
  have hb : b ≤ (s + 1) * b + 1 := (Nat.le_mul_of_pos_left b s.succ_pos).trans (Nat.le_succ _)
  exact ⟨coeff _ _, height_bound_monic_partial_sum (coeff _) ((Nat.lt_succ_iff.1 σ.coefficient_index.2).trans hb),
    fun _ => height_bound_partial_sum_succ (coeff _) hb,
    fun f => height_bound_monic_partial_sum (coeff _) ((Nat.lt_succ_iff.1 (σ.coeff_index_map f).2).trans hb),
    fun _ => param_poly_height_bound (by simp) _⟩

def tree_weight_function (𝓜 : auxiliary_structure_system_frame Empty s Φ B) : Bool ⊕ Φ × Bool → Polynomial (MvPolynomial (Empty ⊕ Fin s) ℤ)
  | .inl false => Polynomial.C 𝓜.dl
  | .inl true => 𝓜.W
  | .inr (f, false) => 𝓜.el f
  | .inr (f, true) => 𝓜.mp f

def base_counting_bound_implies_conjunction_of_bounds (b : ℕ) (𝓜 : auxiliary_structure_system_frame Empty s Φ B) : index_type_for_finite_construction Φ B s b → ℤ :=
  Sum.elim (fun q => ((tree_weight_function 𝓜 q.1).coeff q.2.1).coeff (fin_indexed_finsupp_sum Empty q.2.2))
    fun q => (𝓜.P q.1).coeff (fin_indexed_finsupp_sum Empty q.2)

variable {X : ℕ} {𝓜 : auxiliary_structure_system_frame Empty s Φ B}

theorem coefficients_satisfy_property (h : model_bounded_data X b 𝓜) (j : Bool ⊕ Φ × Bool) (k : ℕ) : choice_admissibility X b ((tree_weight_function 𝓜 j).coeff k) := by
  rcases j with (_ | _) | ⟨f, _ | _⟩
  · rw [tree_weight_function, Polynomial.coeff_C]
    split_ifs
    · exact h.1
    · exact ⟨by simp, by simp [mv_polynomial_coefficient_sum_abs]⟩
  · exact h.2.1.2 k
  · exact (h.2.2.1 f).1.2 k
  · exact (h.2.2.1 f).2.2 k

theorem coefficient_map_agrees (h : model_bounded_data X b 𝓜) (j : Bool ⊕ Φ × Bool) {k : ℕ} (hk : k < b + 1) :
    eval2_hom_substitution (base_counting_bound_implies_conjunction_of_bounds b 𝓜) (param_poly_with_seed B s b j k) = (tree_weight_function 𝓜 j).coeff k :=
  coeff_recovery _ (coefficients_satisfy_property h j k).1 fun a => by
    simp only [base_counting_bound_implies_conjunction_of_bounds, Sum.elim_inl, Nat.mod_eq_of_lt hk]

theorem monic_polynomial_reconstruction (h : model_bounded_data X b 𝓜) (j : Bool ⊕ Φ × Bool) (hm : (tree_weight_function 𝓜 j).Monic)
    (hd : (tree_weight_function 𝓜 j).natDegree ≤ b) :
    (Polynomial.X ^ (tree_weight_function 𝓜 j).natDegree + partial_sum_polynomial_parametric_polynomial_construction_2 (param_poly_with_seed B s b j) (tree_weight_function 𝓜 j).natDegree).map
      (eval2_hom_substitution (base_counting_bound_implies_conjunction_of_bounds b 𝓜)) = tree_weight_function 𝓜 j := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    partial_sum_map_ring_hom _ (g := param_poly_with_seed B s b j) (g' := fun k => (tree_weight_function 𝓜 j).coeff k) (n := (tree_weight_function 𝓜 j).natDegree)
      fun k hk => coefficient_map_agrees h j (hk.trans (Nat.lt_succ_of_le hd))]
  exact hm.as_sum.symm

def sigma_from_multivariate_data (h : model_bounded_data X b 𝓜) : tree_structure_parametric_polynomial_construction_2 Φ B s b where
  inv := 𝓜.inv
  fr := 𝓜.fr
  root := 𝓜.root
  par := 𝓜.par
  pos := 𝓜.pos
  u := 𝓜.u
  u' := 𝓜.u'
  lattice_elem_from_scalars := 𝓜.lattice_elem_from_scalars
  rk β := ⟨𝓜.rk β, Nat.lt_succ_of_le (𝓜.relfinrank_le_poly_degree β)⟩
  coefficient_index := ⟨𝓜.W.natDegree, Nat.lt_succ_of_le h.2.1.1⟩
  coeff_index_map f := ⟨(𝓜.mp f).natDegree, Nat.lt_succ_of_le (h.2.2.1 f).2.1⟩
  adjoin_single_finite_dim_le_degree := 𝓜.adjoin_single_finite_dim_le_degree
  step := 𝓜.step

theorem tree_property_of_extended_sigma (h : model_bounded_data X b 𝓜) : structure_equivalence_under_substitution (sigma_from_multivariate_data h).make_instance (base_counting_bound_implies_conjunction_of_bounds b 𝓜) 𝓜 where
  tree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  poly := ⟨(coefficient_map_agrees h (.inl false) b.succ_pos).trans Polynomial.coeff_C_zero,
    monic_polynomial_reconstruction h (.inl true) 𝓜.monic.1 h.2.1.1,
    fun f => ⟨(partial_sum_map_ring_hom _ (g := param_poly_with_seed B s b (.inr (f, false))) (g' := fun k => (𝓜.el f).coeff k)
        fun _ hk => coefficient_map_agrees h (.inr (f, false)) hk).trans
        (Polynomial.as_sum_range_C_mul_X_pow' (𝓜.el f) (Nat.lt_succ_of_le (h.2.2.1 f).1.1)).symm,
      monic_polynomial_reconstruction h (.inr (f, true)) (𝓜.monic.2 f) (h.2.2.1 f).2.1⟩,
    fun β => coeff_recovery _ (h.2.2.2 β).1 fun _ => rfl⟩

end parametric_polynomial_construction
open parametric_polynomial_construction

theorem main_result_implies_finite_cover_existence : finite_cover_existence_algebraic_height_bounds_5 := by
  intro Φ B _ _ s b
  haveI := tree_structure_finite (Φ := Φ) (B := B) (s := s) (b := b)
  refine ⟨Set.range tree_structure_parametric_polynomial_construction_2.make_instance, Set.finite_range _, ?_, fun X 𝓜 h =>
    ⟨_, ⟨sigma_from_multivariate_data h, rfl⟩, base_counting_bound_implies_conjunction_of_bounds b 𝓜, tree_property_of_extended_sigma h, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact σ.extended_structure_satisfies_bound
  · rintro (q | q)
    · exact coeff_natAbs_bound (coefficients_satisfy_property h q.1 q.2.1) _
    · exact coeff_natAbs_bound (h.2.2.2 q.1) _

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
