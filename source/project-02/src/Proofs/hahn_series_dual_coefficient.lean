import Proofs.valuation_approximation_hierarchy

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy.hahn_series_dual_coefficient
open valuation_derivation_degree.V Module WithZero
open scoped Classical LaurentSeries

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem hahn_series_algebra_map_image (J : L →ₐ[K] K⸨X⸩) (a : K) : J (algebraMap K L a) = HahnSeries.single 0 a := by
  rw [J.commutes]; simp [HahnSeries.algebraMap_apply']

theorem alg_hom_smul_coeff (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (n : ℤ) : (J (a • z)).coeff n = a * (J z).coeff n := by
  rw [Algebra.smul_def, map_mul, hahn_series_algebra_map_image, HahnSeries.coeff_single_zero_mul]

def dual_coefficient_map (J : L →ₐ[K] K⸨X⸩) (w : L) (D : valuation_finsupp_type K L) (n : ℤ) : Dual K (bounded_element_submodule D) where
  toFun z := (J (z / w)).coeff n
  map_add' y z := by simp [add_div]
  map_smul' a z := by simp only [Submodule.coe_smul, smul_div_assoc, alg_hom_smul_coeff, RingHom.id_apply, smul_eq_mul]

theorem dual_coefficient_map_apply (J : L →ₐ[K] K⸨X⸩) (w : L) (D : valuation_finsupp_type K L) (n : ℤ) (z : bounded_element_submodule D) :
    dual_coefficient_map J w D n z = (J (z / w)).coeff n := rfl

theorem valuation_mul_coeff_eq (k : ℕ) (p q : K⸨X⸩) (hp : ∀ l < -(k : ℤ), p.coeff l = 0) (hq : ∀ l < 0, q.coeff l = 0) :
    (p * q).coeff (-1) = ∑ i : Fin k, p.coeff (-i - 1) * q.coeff i := by
  induction k generalizing p with
  | zero =>
    by_contra c
    obtain ⟨a, ha, b, hb, e⟩ := HahnSeries.support_mul_subset (x := p) (y := q) (a := -1) (by simpa using c)
    have h1 : ¬ a < -((0 : ℕ) : ℤ) := fun t => ha (hp a t)
    have h2 : ¬ b < 0 := fun t => hb (hq b t)
    simp only at e
    omega
  | succ k ih =>
    have e := ih (p - HahnSeries.single (-(k : ℤ) - 1) (p.coeff (-k - 1))) fun l hl => by
      rcases eq_or_ne l (-k - 1) with rfl | ne
      · simp
      · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne ne, hp l (by omega), sub_zero]
    have e' := HahnSeries.coeff_single_mul_add (r := p.coeff (-k - 1)) (x := q) (a := (k : ℤ)) (b := -k - 1)
    rw [show (k : ℤ) + (-k - 1) = -1 by ring] at e'
    rw [sub_mul, HahnSeries.coeff_sub, e', sub_eq_iff_eq_add] at e
    rw [e, Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by have := i.2; omega), sub_zero]
    rfl

theorem point_in_open_range_via_stalk {A B V : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup V]
    [Module K V] [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K V] (T : A →ₗ[K] V)
    (S : B →ₗ[K] Dual K V) (h : ∀ a b, S b (T a) = 0)
    (hd : finrank K V + finrank K T.ker + finrank K S.ker ≤ finrank K A + finrank K B) {v : V} (frame_derivative_formula : ∀ b, S b v = 0) :
    v ∈ T.range := by
  have m : ∀ v, v ∈ S.range.dualCoannihilator ↔ ∀ b, S b v = 0 := fun v => by
    rw [Submodule.mem_dualCoannihilator]
    exact ⟨fun t b => t _ ⟨b, rfl⟩, by rintro t _ ⟨b, rfl⟩; exact t b⟩
  have := T.finrank_range_add_finrank_ker
  have := S.finrank_range_add_finrank_ker
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq S.range
  rw [Submodule.eq_of_le_of_finrank_le (S₁ := T.range) (S₂ := S.range.dualCoannihilator)
    (by rintro _ ⟨a, rfl⟩; exact (m _).2 (h a)) (by omega)]
  exact (m v).2 frame_derivative_formula

variable [IsAlgClosed K] [transcendence_cone_data K L]

theorem finrank_bound_by_natDegree {D E : valuation_finsupp_type K L} (N : Submodule K (bounded_element_submodule D)) (h : ∀ z ∈ N, z.1 ∈ bounded_element_submodule E) : finrank K N ≤ bounded_dimension E := by
  rw [← Submodule.finrank_map_subtype_eq]
  exact Submodule.finrank_mono (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

theorem fifty_times_product_le {d : Derivation K L L} {C : valuation_finsupp_type K L} (hd : d ≠ 0) (hC : derivation_valuation_condition_valuation_derivation_degree d C) {x : place_type_measure_minkowski_constructions K L} {u : L}
    (hu : x.to_fin_conversion u = 1) (φ : L) (n : ℤ) : x.1 (φ / d u) ≤ exp n ↔ x.1 φ ≤ exp (C x + n) := by
  rw [map_div₀, (derivation_of_unit_nonzero_val hd x hu).2, x.v_factors_through_W (derivation_of_unit_nonzero_val hd x x.valuation_uniformizer_properties.2.1).1, ← hC x, div_le_iff₀ exp_pos, ← exp_add,
    add_comm]

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_approximation_hierarchy.hahn_series_dual_coefficient
