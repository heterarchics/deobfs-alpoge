import Proofs.theta_function_lattice_3
import Proofs.galois_stabilizer_p_adic
import Proofs.padic_norm_bounds_2

namespace vanishing_ideal_cone_geometry.integral_lattice_valuation

open Complex ring_automorphism_lifting ring_automorphism_lifting.K galois_stabilizer_arithmetic Polynomial Matrix

theorem abbrev_polynomial_in_X {q : ℕ} [Fact q.Prime] (ε : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl q) (K : intermediate_field_Q_galois_stabilizer_arithmetic) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)
  obtain ⟨π, hπ⟩ := (padic_norm_roots_of_unity.height_one_ideal j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((padic_norm_roots_of_unity.height_one_ideal j).valuation K w), ?_⟩⟩
  · rw [← padic_norm_roots_of_unity.valuation_le_one_iff_norm_le_one_padic_norm_bounds_and_embeddings, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact padic_norm_roots_of_unity.norm_formula_via_valuation j hπ hw

section
variable {n : Type}

theorem membership_via_pair_embedding {a : pair_of_rational_vectors n} : a ∈ integer_lattice_vanishing_ideal_cone_geometry n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem injective_integral_lattice_valuation : Function.Injective (vanishing_ideal_cone_geometry.replace_form : pair_of_rational_vectors n → V n) := fun a b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem integral_iff_image_in_lattice {a : pair_of_rational_vectors n} : a ∈ integer_lattice_vanishing_ideal_cone_geometry n ↔ ∃ l, vanishing_ideal_cone_geometry.replace_form a = energy_vector l :=
  membership_via_pair_embedding.trans (exists_congr fun l => by
    rw [← injective_integral_lattice_valuation.eq_iff]
    exact Eq.congr_right (by ext <;> simp [vanishing_ideal_cone_geometry.replace_form, energy_vector]))

theorem rational_element_has_preimage_integral_lattice_valuation {x : V n} (h : IsRat x) : ∃ a, vanishing_ideal_cone_geometry.replace_form a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [vanishing_ideal_cone_geometry.replace_form, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [vanishing_ideal_cone_geometry.replace_form, ← this, m0]

variable [Fintype n]

theorem norm_le_one_clears_denominator (a : pair_of_rational_vectors n) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ integer_lattice_vanishing_ideal_cone_geometry n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem integral_pair_integer_invariant {a b : pair_of_rational_vectors n} (ha : a ∈ integer_lattice_vanishing_ideal_cone_geometry n) (hb : b ∈ integer_lattice_vanishing_ideal_cone_geometry n) :
    ∃ s t : ℤ, alternating_dot_product a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := membership_via_pair_embedding.1 ha
  obtain ⟨y, rfl⟩ := membership_via_pair_embedding.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by simp [alternating_dot_product, dotProduct], by simp [dotProduct]⟩

end

variable {σ : RingAut ℂ} {M : ℕ}
end vanishing_ideal_cone_geometry.integral_lattice_valuation
