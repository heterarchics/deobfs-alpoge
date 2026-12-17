import Proofs.valuation_ring_axiom_levels
import Proofs.valuation_ring_extension_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_membership
open valuation_derivation_degree.V Polynomial
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L} {k : ℕ}
  {Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m} {R : Subring K}

theorem unit_nonzero_valuation_subring_membership_2 (h : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) (b : Bool) : Δ.u b ≠ 0 := by
  obtain ⟨β, -, hβ⟩ := h.cover b
  obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hβ ▸ one_ne_zero)
  exact fun e => (h.local_deriv_bound b c hc).2.2.2.2.1 (by rw [e, zero_div])

theorem span_target_in_B {y : L} (hy : span_over_subring R Δ.e y) (b : Bool) : y / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := hy
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (algebra_map_mem_gen (ha i)) (mem_gen_of_mem_set ⟨i, rfl⟩)

theorem ring_b_le_R (h : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) (W : ValuationSubring L) (hW : ∀ a ∈ R, algebraMap K L a ∈ W) :
    ∃ b, Δ.ring R b ≤ W.toSubring := by
  have : ∃ b, Δ.φ b ∈ W := (W.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨b, hb⟩ := this
  refine ⟨b, gen_le_iff.2 ⟨hW, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  have le : gen R {Δ.φ b} ≤ W.toSubring := gen_le_iff.2 ⟨hW, Set.singleton_subset_iff.2 hb⟩
  have hi : IsIntegral W (Δ.e i / Δ.u b) :=
    (mem_adjoin_iff_isIntegral_valuation_ring_axioms.1 (h.integral b i)).map_of_comp_eq (Subring.inclusion le) (RingHom.id L) rfl
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact show Δ.e i / Δ.u b ∈ W from hw ▸ w.2

theorem val_poly_in_subring (c : reduction_problem_data K L m) {C : Subring L} {p : K[X][Y]} (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (h : c.φ ∈ C) (h' : c.z ∈ C) : c.val p ∈ C := by
  rw [reduction_problem_data.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem h' _)
  rw [Algebra.smul_def]
  exact mul_mem (hp i j) (pow_mem h _)

theorem val_in_ring (h : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) {b : Bool} {c : reduction_problem_data K L m} (hc : c ∈ Δ.torsor_construction b) : c.val c.h ∈ Δ.ring R b := by
  obtain ⟨h1, h2, h3, -⟩ := h.local_deriv_bound b c hc
  exact val_poly_in_subring c (fun i j => algebra_map_mem_gen (h2.coeff i j).2) (h1 ▸ (h.mem b).2) h3

theorem ring_closure_eq_ring (h : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) {b : Bool} {c : reduction_problem_data K L m} (hc : c ∈ Δ.torsor_construction b) :
    Subring.closure (insert (c.val c.h)⁻¹ (Δ.ring R b : Set L)) = c.ring R := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.local_deriv_bound b c hc
  apply le_antisymm
  · rw [Subring.closure_le, Set.insert_subset_iff]
    exact ⟨mem_gen_of_mem_set (by simp), gen_le_iff.2 ⟨fun a => algebra_map_mem_gen, Set.range_subset_iff.2 h4⟩⟩
  · refine gen_le_iff.2 ⟨fun a ha => Subring.subset_closure (.inr (algebra_map_mem_gen ha)), ?_⟩
    rintro _ (rfl | rfl | rfl)
    · exact Subring.subset_closure (.inr (h1 ▸ (h.mem b).2))
    · exact Subring.subset_closure (.inr h3)
    · exact Subring.subset_closure (.inl rfl)

theorem subalgebra_inclusion (h : Δ.good_function_structure_probabilistic_independence_bounds R Q d k) (W : ValuationSubring L) {b : Bool} (hW : Δ.ring R b ≤ W.toSubring) :
    ∃ c ∈ Δ.torsor_construction b, c.ring R ≤ W.toSubring := by
  obtain ⟨β, hb, hβ⟩ := h.cover b
  have : ∃ c ∈ Δ.torsor_construction b, 1 ≤ W.valuation (β c * c.val c.h) := by
    by_contra! H
    have := W.valuation.map_sum_lt one_ne_zero H
    simp [hβ] at this
  obtain ⟨c, hc, h1⟩ := this
  refine ⟨c, hc, ?_⟩
  rw [← ring_closure_eq_ring h hc, Subring.closure_le, Set.insert_subset_iff]
  refine ⟨(W.valuation_le_one_iff _).1 ?_, hW⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ (h1.trans ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hb c)))

variable (A : extended_polynomial_valuation_conditions Q d k)

def mv_polynomial_var_image (x : Fin A.n × Σ j, Fin (A.Δ j).n ⊕ Bool) : L :=
  if x.2.1 ∈ A.J then algebraMap K L (A.ρ x.1 * A.r x.2.1) * x.2.2.elim (A.Δ x.2.1).e (A.Δ x.2.1).u else 0

theorem elem_map_nonzero {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : mv_polynomial_var_image A (j, ⟨j, .inr b⟩) ≠ 0 := by
  simp [mv_polynomial_var_image, hj, (A.ne j hj).1, (A.ne j hj).2, unit_nonzero_valuation_subring_membership_2 (A.good j hj) b]

theorem valuation_of_elem_map [CharZero K] {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) :
    witt_bilinear_form (mv_polynomial_var_image A) (j, ⟨j, .inr b⟩) = (A.Δ j).ring (witt_bilinear_form A.ρ j) b := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have h1 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).1
  have h2 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).2
  have h3 := unit_nonzero_valuation_subring_membership_2 (A.good j hj) b
  apply le_antisymm
  · rw [witt_bilinear_form, Subring.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨⟨i, j', a⟩, rfl⟩)
    · rw [← map_ratCast (algebraMap K L)]
      exact algebra_map_mem_gen (Subring.subset_closure (.inl ⟨q, rfl⟩))
    by_cases hj' : j' ∈ A.J
    swap
    · simp [mv_polynomial_var_image, hj']
    obtain ⟨-, g1, g2⟩ := A.glue j hj j' hj'
    have g : span_over_subring (witt_bilinear_form A.ρ j) (A.Δ j).e ((A.r j' / A.r j) • a.elim (A.Δ j').e (A.Δ j').u) := by
      cases a
      · exact g1 _
      · exact g2 _
    have hi : A.ρ i / A.ρ j ∈ witt_bilinear_form A.ρ j := Subring.subset_closure (.inr ⟨i, rfl⟩)
    have := mul_mem (algebra_map_mem_gen hi) (span_target_in_B g b)
    convert SetLike.mem_coe.2 this using 1
    simp only [mv_polynomial_var_image, hj, hj', ite_true, map_mul, map_div₀, Algebra.smul_def, Sum.elim_inr]
    field_simp
  · refine gen_le_iff.2 ⟨?_, ?_⟩
    · change witt_bilinear_form A.ρ j ≤ Subring.comap (algebraMap K L) (witt_bilinear_form (mv_polynomial_var_image A) (j, ⟨j, .inr b⟩))
      rw [witt_bilinear_form, Subring.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
      · exact Subring.subset_closure (.inl ⟨q, (map_ratCast _ _).symm⟩)
      · refine Subring.subset_closure (.inr ⟨(i, ⟨j, .inr b⟩), ?_⟩)
        simp only [mv_polynomial_var_image, hj, ite_true, map_mul, map_div₀, Sum.elim_inr]
        field_simp
    · rintro _ ⟨i, rfl⟩
      refine Subring.subset_closure (.inr ⟨(j, ⟨j, .inl i⟩), ?_⟩)
      simp only [mv_polynomial_var_image, hj, ite_true, map_mul, Sum.elim_inr, Sum.elim_inl]
      field_simp

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_subring_membership
