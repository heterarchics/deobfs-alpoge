import Proofs.cone_existence_chain
import Proofs.homogeneous_vanishing_ideal

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k K) in
abbrev derivation_with_scalar_type : Type := Derivation k K K × K

def apply_derivation_with_scalar (w : derivation_with_scalar_type k K) (y : K) : K := w.1 y + w.2 * y

def localization_subring_at_prime (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.invert_coordinate b)) :
    Subring K where
  carrier := Y.germ_image_set b q
  mul_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := mul_mem h₁ h₂
    convert this using 1
    push_cast
    ring
  one_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, fun h => (q.isPrime.mem_or_mem h).elim hs₁ hs₂, ?_⟩
    have := add_mem (mul_mem s₂.2 h₁) (mul_mem s₁.2 h₂)
    convert this using 1
    push_cast
    ring
  zero_mem' := ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simp⟩
  neg_mem' := by
    rintro w ⟨s, hs, h⟩
    exact ⟨s, hs, by simpa using neg_mem h⟩

def eval_poly_divided_by_power {s : ℕ} (Y₀ : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (l : Fin s) : K :=
  aeval Y₀.x (g l) / Y₀.x b₀ ^ d

def span_of_eval_divided_by_power {s : ℕ} (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) : Submodule (Y.invert_coordinate b) K :=
  Submodule.span (Y.invert_coordinate b) (Set.range (eval_poly_divided_by_power Y₀ g d b₀))

def derivation_stabilizing_submodule (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) (J : Submodule (Y.invert_coordinate b) K) :
    Submodule (Y.invert_coordinate b) (derivation_with_scalar_type k K) where
  carrier := {w | (∀ a ∈ Y.invert_coordinate b, w.1 a ∈ Y.invert_coordinate b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
    w.2 + w.1 (Y.x b) / Y.x b ∈ Y.invert_coordinate b}
  add_mem' := by
    rintro w₁ w₂ ⟨h₁, j₁, e₁⟩ ⟨h₂, j₂, e₂⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · simpa using add_mem (h₁ a ha) (h₂ a ha)
    · simpa using J.add_mem (j₁ h hh) (j₂ h hh)
    · have := add_mem e₁ e₂
      convert this using 1
      simp only [Prod.snd_add, Prod.fst_add, Derivation.add_apply]
      ring
  zero_mem' := ⟨fun a _ => by simp, fun h _ => by simp, by simp⟩
  smul_mem' := by
    rintro r w ⟨h₁, j₁, e₁⟩
    refine ⟨fun a ha => ?_, fun h hh => ?_, ?_⟩
    · change (r : K) * w.1 a ∈ Y.invert_coordinate b
      exact mul_mem r.2 (h₁ a ha)
    · exact J.smul_mem r (j₁ h hh)
    · have := mul_mem r.2 e₁
      convert this using 1
      change (r : K) * w.2 + (r : K) * w.1 (Y.x b) / Y.x b = _
      ring

def dual_annihilator_submodule (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1)) (N : Submodule (Y.invert_coordinate b) (derivation_with_scalar_type k K)) :
    Submodule (Y.invert_coordinate b) (Module.Dual K (derivation_with_scalar_type k K)) where
  carrier := {ω | ∀ w ∈ N, ω w ∈ Y.invert_coordinate b}
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂ w hw
    simpa using add_mem (h₁ w hw) (h₂ w hw)
  zero_mem' := fun w _ => by simp
  smul_mem' := by
    intro r ω h w hw
    change (r : K) * ω w ∈ Y.invert_coordinate b
    exact mul_mem r.2 (h w hw)

def kaehler_smoothness_witness_condition {n s : ℕ} (Y₀ Y : presentation_data_descent_data_frobenius_lifting k K) (g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k) (d : ℕ)
    (b₀ : Fin (Y₀.M + 1)) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.invert_coordinate b)) (z : Fin n → K)
    (a : Fin n → ℕ) (l : Fin s) : Prop :=
  (∀ i, z i ∈ Y.germ_image_set b q ∧ z i ≠ 0 ∧
      ∀ w ∈ Y.germ_image_set b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.germ_image_set b q →
        w / z i ∈ Y.germ_image_set b q) ∧
    (∀ w ∈ Y.germ_image_set b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.germ_image_set b q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
    aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.germ_image_set b q ∧
      ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.germ_image_set b q

theorem smooth_transcendence_witness.local {n s d : ℕ} {Y₀ Y : presentation_data_descent_data_frobenius_lifting k K}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} (h : smooth_transcendence_witness Y₀ Y g d n) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.invert_coordinate b) ∧
      ∃ b₀, Y₀.invert_coordinate b₀ ≤ Y.invert_coordinate b ∧ ∀ q : PrimeSpectrum (Y.invert_coordinate b), q.asIdeal.IsMaximal →
        ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), kaehler_smoothness_witness_condition Y₀ Y g d b₀ b q z a l :=
  h b

theorem ring_element_in_localization (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1))
    (q : PrimeSpectrum (Y.invert_coordinate b)) {w : K} (hw : w ∈ Y.invert_coordinate b) : w ∈ Y.germ_image_set b q :=
  ⟨1, q.asIdeal.ne_top_iff_one.mp q.isPrime.ne_top, by simpa using hw⟩

theorem div_x_b_mem_fractional_ideal (Y : presentation_data_descent_data_frobenius_lifting k K) (b i : Fin (Y.M + 1)) : Y.x i / Y.x b ∈ Y.invert_coordinate b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem homogeneous_poly_divided_by_power_in_local_ring (Y : presentation_data_descent_data_frobenius_lifting k K) (b : Fin (Y.M + 1))
    {F : MvPolynomial (Fin (Y.M + 1)) k} {e : ℕ} (hF : F.IsHomogeneous e) :
    aeval Y.x F / Y.x b ^ e ∈ Y.invert_coordinate b := by
  have h := formally_smooth_jacobian.homogeneous_eval_scaling_formally_smooth_jacobian hF (Y.x b)⁻¹ Y.x
  have hx : (Y.x b)⁻¹ • Y.x = fun i => Y.x i / Y.x b := by
    funext i
    simp [div_eq_inv_mul]
  rw [hx, inv_pow, ← div_eq_inv_mul] at h
  rw [← h, presentation_data_descent_data_frobenius_lifting.invert_coordinate, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨F, rfl⟩

theorem homogeneous_component_index_bound {s : ℕ} {Y₀ Y : presentation_data_descent_data_frobenius_lifting k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {d : ℕ}
    (hg : ∀ l, (g l).IsHomogeneous d) {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    (hb : Y₀.invert_coordinate b₀ ≤ Y.invert_coordinate b) (l : Fin s) : eval_poly_divided_by_power Y₀ g d b₀ l ∈ Y.invert_coordinate b :=
  hb (homogeneous_poly_divided_by_power_in_local_ring Y₀ b₀ (hg l))

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.witt_vector_dual_submodule
