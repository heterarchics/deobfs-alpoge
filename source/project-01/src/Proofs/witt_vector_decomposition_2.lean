import Proofs.witt_poly_coefficient

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)

namespace frobenius_ghost_teichmuller

section section_name_46
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]

omit hp in
theorem witt_vector_init_coeff_number_field_approximation_and_witt_vectors (x : WittVector p B) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

def witt_vector_shift_number_field_approximation_and_witt_vectors (n : ℕ) (x : WittVector p B) : WittVector p B :=
  WittVector.mk p fun i => x.coeff (i + n)

theorem witt_vector_decomposition_number_field_approximation_and_witt_vectors (x : WittVector p B) (n : ℕ) :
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

theorem teichmuller_mul_coeff_frobenius_ghost_teichmuller [CharP B p] (t : B) (g : WittVector p B) (n : ℕ) :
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

theorem init_add_coeff_low {x y : WittVector p B} {n j : ℕ} (hj : j < n) :
    (WittVector.init n x + y).coeff j = (x + y).coeff j := by
  have h := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add (WittVector.init n x) y n)
  have h' := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add x y n)
  simp only [witt_vector_init_coeff_number_field_approximation_and_witt_vectors, hj, ↓reduceIte, WittVector.init_init] at h h'
  rw [h, h']

theorem witt_map_range_coeff {G : Subring B} {x : WittVector p B} :
    x ∈ (WittVector.map (p := p) G.subtype).range ↔ ∀ j, x.coeff j ∈ G := by
  constructor
  · rintro ⟨y, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (y.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩

end section_name_46

section grading_automorphism
variable {σ B : Type} [CommRing B]

def mv_poly_variable_scaling (u : σ → B) : MvPolynomial σ B →+* MvPolynomial σ B :=
  eval₂Hom C fun v => C (u v) * X v

theorem mv_poly_variable_scaling_monomial (u : σ → B) (I : σ →₀ ℕ) (b : B) :
    mv_poly_variable_scaling u (monomial I b) = monomial I ((I.prod fun v e => u v ^ e) * b) := by
  rw [mv_poly_variable_scaling, coe_eval₂Hom, eval₂_monomial]
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
  rw [monomial_eq, ← mul_assoc, ← map_mul, mul_comm b]

theorem mv_poly_variable_scaling_coeff (u : σ → B) (g : MvPolynomial σ B) (I : σ →₀ ℕ) :
    (mv_poly_variable_scaling u g).coeff I = (I.prod fun v e => u v ^ e) * g.coeff I := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial J b =>
    rw [mv_poly_variable_scaling_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add g h hg hh => simp [hg, hh, mul_add]

theorem finsupp_prod_weight_pow {α M : Type} [CommMonoid M] (I : α →₀ ℕ) (w : α → ℕ) (a : M) :
    (I.prod fun v e => (a ^ w v) ^ e) = a ^ Finsupp.weight w I := by
  simp only [← pow_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply,
    Finsupp.sum, smul_eq_mul, mul_comm]

end grading_automorphism

section Filtration
variable {R : Type} [CommRing R]

def laurent_vanishing_above (R : Type) [CommRing R] (D : ℤ) : AddSubgroup (LaurentPolynomial R) where
  carrier := {x | ∀ n, D < n → x.coeff n = 0}
  add_mem' {x y} hx hy n hn := by
    have h1 : x.coeff n = 0 := hx n hn
    have h2 : y.coeff n = 0 := hy n hn
    simp [AddMonoidAlgebra.coeff_add, h1, h2]
  zero_mem' n _ := by simp
  neg_mem' {x} hx n hn := by
    have h1 : x.coeff n = 0 := hx n hn
    simp [AddMonoidAlgebra.coeff_neg, h1]

theorem laurent_vanishing_mul {D E : ℤ} {x y : LaurentPolynomial R} (hx : x ∈ laurent_vanishing_above R D)
    (hy : y ∈ laurent_vanishing_above R E) : x * y ∈ laurent_vanishing_above R (D + E) := by
  classical
  intro n hn
  by_contra h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset x y (Finsupp.mem_support_iff.2 h))
  have ha' : a ≤ D := not_lt.1 fun h' => Finsupp.mem_support_iff.1 ha (hx a h')
  have hb' : b ≤ E := not_lt.1 fun h' => Finsupp.mem_support_iff.1 hb (hy b h')
  omega

theorem laurent_vanishing_mono {D E : ℤ} (h : D ≤ E) : laurent_vanishing_above R D ≤ laurent_vanishing_above R E :=
  fun _ hx n hn => hx n (lt_of_le_of_lt h hn)

theorem laurent_constant_in_vanishing_zero (r : R) : LaurentPolynomial.C r ∈ laurent_vanishing_above R 0 := by
  intro n hn
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne (by omega)]

theorem laurent_T_in_vanishing (n : ℤ) : (LaurentPolynomial.T n : LaurentPolynomial R) ∈
    laurent_vanishing_above R n := by
  intro j hj
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)]

def mv_poly_coeff_subgroup {σ B : Type} [CommRing B] (F : AddSubgroup B) :
    AddSubgroup (MvPolynomial σ B) where
  carrier := {g | ∀ I, g.coeff I ∈ F}
  add_mem' hg hh I := by simpa using F.add_mem (hg I) (hh I)
  zero_mem' I := by simp
  neg_mem' hg I := by simpa using F.neg_mem (hg I)

variable {σ B : Type} [CommRing B]

theorem mv_polynomial_mul_mem_of_add_subgroup_prod {F₁ F₂ F₃ : AddSubgroup B}
    (hF : ∀ x ∈ F₁, ∀ y ∈ F₂, x * y ∈ F₃) {g h : MvPolynomial σ B} (hg : g ∈ mv_poly_coeff_subgroup F₁)
    (hh : h ∈ mv_poly_coeff_subgroup F₂) : g * h ∈ mv_poly_coeff_subgroup F₃ := fun I => by
  classical
  rw [coeff_mul]
  exact sum_mem fun q _ => hF _ (hg _) _ (hh _)

theorem mv_polynomial_ideal_mono {F₁ F₂ : AddSubgroup B} (h : F₁ ≤ F₂) :
    (mv_poly_coeff_subgroup F₁ : AddSubgroup (MvPolynomial σ B)) ≤ mv_poly_coeff_subgroup F₂ :=
  fun _ hg I => h (hg I)

theorem constant_in_ideal_of_add_subgroup {F : AddSubgroup B} {b : B} (hb : b ∈ F) :
    (C b : MvPolynomial σ B) ∈ mv_poly_coeff_subgroup F := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hb
  · exact F.zero_mem

theorem variable_in_ideal_of_one_in_subgroup {F : AddSubgroup B} (h1 : (1 : B) ∈ F) (v : σ) :
    (X v : MvPolynomial σ B) ∈ mv_poly_coeff_subgroup F := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact h1
  · exact F.zero_mem

end Filtration

section Evaluation
variable {p : ℕ} [Fact p.Prime]

theorem ev_map_commute {K A B ι : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {dep : ι → ℕ} (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap K B r)
    (z : valuation_ring_structure p ι A) (Q : computable_with_exp_bound K dep) : φ (ev K dep z Q) = ev K dep (valuation_ring_structure.map φ z) Q := by
  simp only [ev, aeval_def, eval₂_comp_left]
  have h : φ.comp (algebraMap K A) = algebraMap K B := RingHom.ext hφ
  rw [h]
  congr 1

omit [Fact p.Prime] in
theorem eval_congr_on_vars {K S ι : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {z z' : valuation_ring_structure p ι S} (h : ∀ l j, j < n + 1 → (z l).coeff j = (z' l).coeff j)
    (Q : computable_with_exp_bound K fun _ : ι => n + 1) : ev K _ z Q = ev K _ z' Q := by
  simp only [ev]
  congr 2
  funext v
  exact h _ _ v.2

def index_pair_embedding_frobenius_ghost_teichmuller {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    tree_node_tree_pullback_submodule fun _ : ι => n + 1 :=
  ⟨(l, j), h⟩

@[simp] theorem index_pair_fst_eq_l {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (index_pair_embedding_frobenius_ghost_teichmuller n l j h).1.1 = l := rfl

@[simp] theorem index_pair_snd_eq_j {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (index_pair_embedding_frobenius_ghost_teichmuller n l j h).1.2 = j := rfl

omit [Fact p.Prime] in
theorem witt_polynomial_coeff {K ι : Type} [CommRing K] (n : ℕ) (l : ι) (j : ℕ) :
    (teichm_ller_lift p (fun _ : ι => n + 1) K l).coeff j =
      if h : j < n + 1 then X (index_pair_embedding_frobenius_ghost_teichmuller n l j h) else 0 := by
  unfold teichm_ller_lift
  rw [WittVector.coeff_mk]
  rfl

theorem witt_vector_map_compose {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : B →+* D)
    (g : A →+* B) (w : WittVector p A) :
    WittVector.map f (WittVector.map g w) = WittVector.map (f.comp g) w := by
  ext j
  simp [WittVector.map_coeff]

end Evaluation

end frobenius_ghost_teichmuller
end bounded_height_framework_2.witt_vector_valuation_filtration
