import Mathlib
import Proofs.cocycle_fixed_point_data
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def bilinear_form_from_column (R : Type) [Field R] : is_product_function g r R →ₗ[R] is_product_function g r R →ₗ[R] neighborhood_structure r R := LinearMap.mk₂ R make_tuple
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem equals_symmetric_maps_and_von_mangoldt_structure {R : Type} [Field R] (x y : is_product_function g r R) : bilinear_form_from_column R x y = make_tuple x y := rfl
theorem antisymmetric_symmetric_maps_and_von_mangoldt_structure {R : Type} [Field R] (x y : is_product_function g r R) : make_tuple x y = -make_tuple y x := (neg_sub _ _).symm
theorem bracket_self_zero_bounded_integer_lifts_and_rational_submodules {R : Type} [Field R] (x : is_product_function g r R) : make_tuple x x = 0 := sub_self _
theorem norm_mul_group_action_estimates (R : Type) [CommRing R] (γ δ : multiplicative_submultiplicative g) : coord_is_special R (γ * δ) = coord_is_special R γ * coord_is_special R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem norm_one_group_action_estimates (R : Type) [CommRing R] : coord_is_special R (1 : multiplicative_submultiplicative g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem eval_zero_one_eq_sum {K m n V : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [AddCommGroup V]
    [Module K V] (μ : Matrix m n K →ₗ[K] V) (x : Matrix m n K) :
    μ x = ∑ a : m × n, x a.1 a.2 • μ (single a.1 a.2 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [Fintype.sum_prod_type, map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one]

theorem exists_pi_witness {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    ∃ P : V →ₗ[K] V, (∀ x, P x ∈ W) ∧ ∀ x ∈ W, P x = x := by
  obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype ∘ₗ f, fun x => (f x).2, fun x hx => congrArg Subtype.val (LinearMap.congr_fun hf ⟨x, hx⟩)⟩

section
variable {Γ : Type} [Group Γ] {π : Γ →* multiplicative_submultiplicative g}

omit [Group Γ] in
theorem sum_preserves_S {S ι : Type} [Fintype ι] [SetLike S (Γ → ℚ)] [AddSubmonoidClass S (Γ → ℚ)] {A : S} {f : ι → Γ → ℚ}
    (h : ∀ i, f i ∈ A) : (fun γ => ∑ i, f i γ) ∈ A := by
  have h1 := sum_mem (S := A) (t := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem constant_function_in_von_mangoldt_set (a : ℚ) : (fun _ => a) ∈ coeff_existence_over_K π := (coeff_existence_over_K π).algebraMap_mem a
theorem int_matrix_to_rat_mul_galois_matrix_arithmetic {f f' : Γ → ℚ} (h : f ∈ coeff_existence_over_K π) (h' : f' ∈ coeff_existence_over_K π) : (fun γ => f γ * f' γ) ∈ coeff_existence_over_K π := mul_mem h h'
theorem int_matrix_to_rat_add {f f' : Γ → ℚ} (h : f ∈ coeff_existence_over_K π) (h' : f' ∈ coeff_existence_over_K π) : (fun γ => f γ + f' γ) ∈ coeff_existence_over_K π := add_mem h h'
theorem closed_under_sub {f f' : Γ → ℚ} (h : f ∈ coeff_existence_over_K π) (h' : f' ∈ coeff_existence_over_K π) : (fun γ => f γ - f' γ) ∈ coeff_existence_over_K π := sub_mem h h'
theorem ad_mulvec_z_pair {S : Type} [SetLike S (Γ → ℚ)] {A : S} {f f' : Γ → ℚ} (h : f ∈ A) (e : ∀ γ, f' γ = f γ) : f' ∈ A :=
  (funext e : f' = f) ▸ h
def LT_condition_structure (π : Γ →* multiplicative_submultiplicative g) {m n : Type} (x : Γ → Matrix m n ℚ) : Prop := ∀ i j, (fun γ => x γ i j) ∈ coeff_existence_over_K π
theorem scalar_matrix_has_entries_in_von_mangoldt_set : LT_condition_structure π fun γ => coord_is_special ℚ (π γ) := fun i j => Algebra.subset_adjoin ⟨(i, j), rfl⟩
theorem constant_matrix_has_entries_in_von_mangoldt_set {m n : Type} (x : Matrix m n ℚ) : LT_condition_structure π fun _ => x := fun _ _ => constant_function_in_von_mangoldt_set _
theorem LT_condition_structure.mul {m n k : Type} [Fintype n] {x : Γ → Matrix m n ℚ} {y : Γ → Matrix n k ℚ} (h : LT_condition_structure π x) (h' : LT_condition_structure π y) :
    LT_condition_structure π fun γ => x γ * y γ := fun i j => sum_preserves_S fun l => int_matrix_to_rat_mul_galois_matrix_arithmetic (h i l) (h' l j)
theorem LT_condition_structure.height_bind_le {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : LT_condition_structure π x)
    {μ : Γ → Matrix m n ℚ →ₗ[ℚ] ℚ} (hμ : ∀ y, (fun γ => μ γ y) ∈ coeff_existence_over_K π) : (fun γ => μ γ (x γ)) ∈ coeff_existence_over_K π := by
  classical
  exact ad_mulvec_z_pair (sum_preserves_S fun a : m × n => int_matrix_to_rat_mul_galois_matrix_arithmetic (h a.1 a.2) (hμ (single a.1 a.2 1))) fun γ => eval_zero_one_eq_sum _ _
theorem LT_condition_structure.linear_combination_of_evaluations {m n : Type} [Fintype m] [Fintype n] {x : Γ → Matrix m n ℚ} (h : LT_condition_structure π x)
    (μ : Matrix m n ℚ →ₗ[ℚ] ℚ) : (fun γ => μ (x γ)) ∈ coeff_existence_over_K π := h.height_bind_le (μ := fun _ => μ) fun _ => constant_function_in_von_mangoldt_set _

theorem von_mangoldt_function_decomposition {f : Γ → ℚ} (hf : f ∈ coeff_existence_over_K π) : ∃ (ι : Type) (_ : Fintype ι) (u w : ι → Γ → ℚ),
    (∀ k, u k ∈ coeff_existence_over_K π ∧ w k ∈ coeff_existence_over_K π) ∧ ∀ γ δ, f (γ * δ) = ∑ k, u k γ * w k δ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨topologically_generates g, inferInstance, fun k γ => coord_is_special ℚ (π γ) a.1 k, fun k γ => coord_is_special ℚ (π γ) k a.2,
      fun k => ⟨scalar_matrix_has_entries_in_von_mangoldt_set _ _, scalar_matrix_has_entries_in_von_mangoldt_set _ _⟩, fun γ δ => by
        rw [← Matrix.mul_apply, ← norm_mul_group_action_estimates, ← map_mul]; rfl⟩
  | algebraMap a =>
    exact ⟨Unit, inferInstance, fun _ _ => a, fun _ _ => 1, fun _ => ⟨constant_function_in_von_mangoldt_set _, constant_function_in_von_mangoldt_set _⟩, fun γ δ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_coeff_eq_15, h2'⟩ := hy
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', Sum.elim w w', ?_, fun γ δ => ?_⟩
    · rintro (k | k)
      exacts [h1 k, h_coeff_eq_15 k]
    · rw [Fintype.sum_sum_type, Pi.add_apply, h2, h2']; rfl
  | mul x y _ _ hx hy =>
    obtain ⟨ι, _, u, w, h1, h2⟩ := hx
    obtain ⟨ι', _, u', w', h_coeff_eq_15, h2'⟩ := hy
    refine ⟨ι × ι', inferInstance, fun k γ => u k.1 γ * u' k.2 γ, fun k γ => w k.1 γ * w' k.2 γ,
      fun k => ⟨int_matrix_to_rat_mul_galois_matrix_arithmetic (h1 _).1 (h_coeff_eq_15 _).1, int_matrix_to_rat_mul_galois_matrix_arithmetic (h1 _).2 (h_coeff_eq_15 _).2⟩, fun γ δ => ?_⟩
    rw [Fintype.sum_prod_type, Pi.mul_apply, h2, h2', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem von_mangoldt_right_translation {f : Γ → ℚ} (hf : f ∈ coeff_existence_over_K π) (δ : Γ) : (fun γ => f (γ * δ)) ∈ coeff_existence_over_K π :=
  let ⟨_, _, _, _, h1, h2⟩ := von_mangoldt_function_decomposition hf
  ad_mulvec_z_pair (sum_preserves_S fun k => int_matrix_to_rat_mul_galois_matrix_arithmetic (h1 k).1 (constant_function_in_von_mangoldt_set _)) fun γ => h2 γ δ
theorem left_translation_preserves_space {f : Γ → ℚ} (hf : f ∈ coeff_existence_over_K π) (δ : Γ) : (fun γ => f (δ * γ)) ∈ coeff_existence_over_K π :=
  let ⟨_, _, _, _, h1, h2⟩ := von_mangoldt_function_decomposition hf
  ad_mulvec_z_pair (sum_preserves_S fun k => int_matrix_to_rat_mul_galois_matrix_arithmetic (constant_function_in_von_mangoldt_set _) (h1 k).2) fun γ => h2 δ γ
theorem inversion_preserves_space {f : Γ → ℚ} (hf : f ∈ coeff_existence_over_K π) : (fun γ => f γ⁻¹) ∈ coeff_existence_over_K π := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have h : LT_condition_structure π fun γ => (-J (Fin g) ℤ).map (Int.castRingHom ℚ) * (coord_is_special ℚ (π γ))ᵀ *
        (J (Fin g) ℤ).map (Int.castRingHom ℚ) :=
      ((constant_matrix_has_entries_in_von_mangoldt_set _).mul fun i j => scalar_matrix_has_entries_in_von_mangoldt_set j i).mul (constant_matrix_has_entries_in_von_mangoldt_set _)
    refine ad_mulvec_z_pair (h a.1 a.2) fun γ => ?_
    have e : (coord_is_special ℚ (π γ))ᵀ = ((π γ).1ᵀ).map (Int.castRingHom ℚ) := rfl
    beta_reduce
    rw [e, ← Matrix.map_mul, ← Matrix.map_mul, ← SymplecticGroup.coe_inv, ← map_inv]
    rfl
  | algebraMap a => exact constant_function_in_von_mangoldt_set a
  | add x y _ _ hx hy => exact int_matrix_to_rat_add hx hy
  | mul x y _ _ hx hy => exact int_matrix_to_rat_mul_galois_matrix_arithmetic hx hy
end

theorem co : complex_torus_lattice := fun _ _ _ _ f hf => by
  refine ⟨inversion_preserves_space hf, fun δ δ' => left_translation_preserves_space (von_mangoldt_right_translation hf δ') δ, ?_⟩
  obtain ⟨ι, _, u, w, h1, h2⟩ := von_mangoldt_function_decomposition hf
  exact ⟨_, u ∘ (Fintype.equivFin ι).symm, w ∘ (Fintype.equivFin ι).symm, fun k => h1 _, fun γ δ => by
    rw [h2, ← Equiv.sum_comp (Fintype.equivFin ι).symm]; rfl⟩

theorem submodule_shift_invariance_symmetric_maps_and_von_mangoldt_structure : submodule_shift_invariance_good_uniformization_hypotheses := by
  intro g Γ _ π 𝒩 ι _ m t hmul hR hm hs δ₀
  classical
  choose κ _ u w h1 h2 using fun a => von_mangoldt_function_decomposition (hm a).1
  let Φ : ((Σ a, κ a) → ℚ) →ₗ[ℚ] Γ → ℚ := Fintype.linearCombination ℚ fun i γ => u i.1 i.2 γ * t i.1 γ
  have hΦ : ∀ δ γ, Φ (fun i => w i.1 i.2 δ) γ = ∑ a, m a (γ * δ) * t a γ := fun δ γ => by
    simp only [Φ, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2, Finset.sum_mul,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨P, hP1, hP2⟩ := exists_pi_witness (𝒩.comap Φ)
  have hw : ∀ δ, (fun i : Σ a, κ a => w i.1 i.2 δ) ∈ 𝒩.comap Φ := fun δ =>
    ad_mulvec_z_pair (A := 𝒩) (𝒩.sub_mem (hR _ hs δ) (sum_preserves_S fun a => hmul _ (von_mangoldt_right_translation (hm a).1 δ) _ ((hm a).2 δ))) fun γ => by
      rw [hΦ, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Pi.mul_apply]; ring
  refine ad_mulvec_z_pair (sum_preserves_S fun i : Σ a, κ a => hmul _ (inversion_preserves_space (von_mangoldt_right_translation (h1 i.1 i.2).2 δ₀)) _
    (hP1 (Pi.single i 1))) fun γ => ?_
  have h3 := hΦ (γ⁻¹ * δ₀) γ
  rw [mul_inv_cancel_left, ← hP2 _ (hw _), pi_eq_sum_univ' (fun i : Σ a, κ a => w i.1 i.2 (γ⁻¹ * δ₀))] at h3
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
  exact h3.symm

theorem coboundary_representative_existence_thm : coboundary_representative_existence := by
  intro g r Γ _ π b K hM hb h
  obtain ⟨P, hP1, hP2⟩ := exists_pi_witness K
  obtain ⟨s, t, ht, hs⟩ := hM (Set.range fun (a : fin_g_coproduct g × Fin r) γ => (b γ - P (b γ)) a.1 a.2) (Set.finite_range _) (by
    rintro _ ⟨a, rfl⟩
    exact h (entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ (LinearMap.id - P)) fun x hx => by simp [hP2 x hx])
  refine ⟨∑ δ ∈ s, t δ • b δ, fun γ => ?_⟩
  have e1 : b γ + coord_is_special ℚ (π γ) * ∑ δ ∈ s, t δ • b δ = ∑ δ ∈ s, t δ • b (γ * δ) := by
    simp only [hb, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ht, one_smul, Matrix.mul_sum, Matrix.mul_smul]
  have e2 : ∑ δ ∈ s, t δ • (b (γ * δ) - P (b (γ * δ))) = ∑ δ ∈ s, t δ • (b δ - P (b δ)) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hs _ ⟨(i, j), rfl⟩ γ
  simp only [smul_sub, Finset.sum_sub_distrib] at e2
  rw [e1, sub_eq_sub_iff_sub_eq_sub.1 e2]
  exact K.sub_mem (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _)) (K.sum_mem fun _ _ => K.smul_mem _ (hP1 _))

section
variable {Γ : Type} [Group Γ] {π : Γ →* multiplicative_submultiplicative g} {b : Γ → is_product_function g r ℚ} {c : Γ → neighborhood_structure r ℚ} {B : Submodule ℚ (is_product_function g r ℚ)}
  {L : Sub r}

theorem dot_product_bounded_by_one (A : full_data_structure_good_uniformization_hypotheses π b c B L) {μ : Γ → is_product_function g r ℚ →ₗ[ℚ] ℚ} (hμ : ∀ x, (fun γ => μ γ x) ∈ coeff_existence_over_K π)
    (h : (fun γ => μ γ (b γ)) ∈ coeff_existence_over_K π) (δ : Γ) : ∀ x ∈ B, μ δ x = 0 := by
  have e : ∀ γ δ, μ δ (b γ) = ∑ a : fin_g_coproduct g × Fin r, μ δ (single a.1 a.2 1) * b γ a.1 a.2 := fun γ δ => by
    rw [eval_zero_one_eq_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine A.preservation_under_map_congruence_adic_lifting _ (ad_mulvec_z_pair (A := Subalgebra.toSubmodule (coeff_existence_over_K π)) (submodule_shift_invariance_symmetric_maps_and_von_mangoldt_structure g Γ π _ (fin_g_coproduct g × Fin r)
    (fun a γ => μ γ (single a.1 a.2 1)) (fun a γ => b γ a.1 a.2) (fun f hf n hn => (coeff_existence_over_K π).mul_mem hf hn)
    (fun n hn δ => von_mangoldt_right_translation hn δ) (fun a => ⟨hμ _, fun δ => ?_⟩) (ad_mulvec_z_pair h fun γ => (e γ γ).symm) δ) fun γ => e γ δ)
  exact ad_mulvec_z_pair ((scalar_matrix_has_entries_in_von_mangoldt_set.mul (constant_matrix_has_entries_in_von_mangoldt_set (b δ))) a.1 a.2) fun γ => by rw [A.cocycle_property.big_o_mul_continuous_at, Matrix.add_apply, add_sub_cancel_left]

theorem ad_h_eigenvalue_two (A : full_data_structure_good_uniformization_hypotheses π b c B L) (l : neighborhood_structure r ℚ →ₗ[ℚ] ℚ) (q : is_product_function g r ℚ →ₗ[ℚ] is_product_function g r ℚ →ₗ[ℚ] ℚ)
    {ν : Γ → is_product_function g r ℚ →ₗ[ℚ] ℚ} {n : Γ → ℚ} (hν : ∀ x, (fun γ => ν γ x) ∈ coeff_existence_over_K π) (hn : n ∈ coeff_existence_over_K π)
    (h : ∀ γ, l (c γ) + q (b γ) (b γ) = ν γ (b γ) + n γ) : (∀ S ∈ L, l S = 0) ∧ ∀ x ∈ B, q x x = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : is_product_function g r ℚ →ₗ[ℚ] is_product_function g r ℚ →ₗ[ℚ] ℚ, ∀ x y, β x y = 2⁻¹ * l (make_tuple x y) + q x y + q y x :=
    ⟨(2⁻¹ : ℚ) • (bilinear_form_from_column ℚ).compr₂ l + q + q.flip, fun _ _ => rfl⟩
  have hy : ∀ δ, LT_condition_structure π fun γ => coord_is_special ℚ (π γ) * b δ := fun δ => scalar_matrix_has_entries_in_von_mangoldt_set.mul (constant_matrix_has_entries_in_von_mangoldt_set _)
  have h1 : ∀ δ, ∀ x ∈ B, β x (b δ) = ν δ x - ν 1 x := by
    intro δ x hx
    have h2 := dot_product_bounded_by_one A (μ := fun γ => β.flip (coord_is_special ℚ (π γ) * b δ) - ν (γ * δ) + ν γ)
      (fun x => int_matrix_to_rat_add (closed_under_sub ((hy δ).linear_combination_of_evaluations (β x)) (von_mangoldt_right_translation (hν x) δ)) (hν x))
      (ad_mulvec_z_pair (closed_under_sub (closed_under_sub (int_matrix_to_rat_add ((hy δ).height_bind_le (μ := fun γ => ν (γ * δ)) fun x => von_mangoldt_right_translation (hν x) δ)
        (closed_under_sub (von_mangoldt_right_translation hn δ) hn)) (constant_function_in_von_mangoldt_set (l (c δ))))
        ((hy δ).height_bind_le (μ := fun γ => q (coord_is_special ℚ (π γ) * b δ)) fun x => (hy δ).linear_combination_of_evaluations (q.flip x))) fun γ => by
        have e1 := h (γ * δ)
        have e2 := h γ
        rw [A.cocycle_property.sandwich_mul_distrib, A.cocycle_property.big_o_mul_continuous_at] at e1
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, hβ,
          smul_eq_mul] at e1 ⊢
        linarith) 1 x hx
    simp only [map_one, norm_one_group_action_estimates, Matrix.one_mul, one_mul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply] at h2
    linarith
  have h2 : ∀ x ∈ B, ∀ y ∈ B, β x y = 0 := fun x hx =>
    A.preservation_under_map_congruence_adic_lifting _ (ad_mulvec_z_pair (closed_under_sub (hν x) (constant_function_in_von_mangoldt_set (ν 1 x))) fun δ => h1 δ x hx)
  have h3 : ∀ x ∈ B, q x x = 0 := fun x hx => by
    have := h2 x hx x hx
    rw [hβ, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, map_zero] at this
    linarith
  have h4 : ∀ x ∈ B, ∀ y ∈ B, l (make_tuple x y) = 0 := fun x hx y hy => by
    have e1 := h2 x hx y hy
    have e2 := h2 y hy x hx
    rw [hβ] at e1 e2
    rw [antisymmetric_symmetric_maps_and_von_mangoldt_structure y x, map_neg] at e2
    linarith
  have h5 : ∀ γ, l (c γ) = ν 1 (b γ) + n γ := fun γ => by
    have e1 := h γ
    have e2 := h1 γ _ (A.mem γ).1
    rw [h2 _ (A.mem γ).1 _ (A.mem γ).1] at e2
    rw [h3 _ (A.mem γ).1] at e1
    linarith
  have reduction_coordinate_height_dichotomy : ∀ γ δ, ν 1 (coord_is_special ℚ (π γ) * b δ) - ν 1 (b δ) = n γ + n δ - n (γ * δ) := fun γ δ => by
    have e1 := h5 (γ * δ)
    rw [A.cocycle_property.sandwich_mul_distrib, A.cocycle_property.big_o_mul_continuous_at, map_add, map_add, map_add, map_smul, h4 _ (A.mem γ).1 _ (A.lift_matrix_invariance γ _ (A.mem δ).1),
      smul_zero, h5, h5] at e1
    linarith
  have h7 : ∀ γ δ, n (γ * δ) = n γ + n δ := fun γ δ => by
    have e1 : ν 1 (coord_is_special ℚ (π γ) * b δ) - ν 1 (b δ) = 0 :=
      A.preservation_under_map_congruence_adic_lifting (ν 1 ∘ₗ mulLeftLinearMap (Fin r) ℚ (coord_is_special ℚ (π γ)) - ν 1)
        (ad_mulvec_z_pair (closed_under_sub (int_matrix_to_rat_add (constant_function_in_von_mangoldt_set (n γ)) hn) (left_translation_preserves_space hn γ)) fun δ => reduction_coordinate_height_dichotomy γ δ) _ (A.mem δ).1
    linarith [reduction_coordinate_height_dichotomy γ δ]
  obtain ⟨s, t, ht, hs⟩ := A.mean {n} (Set.finite_singleton _) (Set.singleton_subset_iff.2 hn)
  refine ⟨A.commutator_idempotent_decomposition l (-ν 1) h4 fun γ => ?_, h3⟩
  have e1 := hs n rfl γ
  simp only [h7, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht] at e1
  rw [h5, LinearMap.neg_apply]
  linarith

def height_bound_implications (π : Γ →* multiplicative_submultiplicative g) (b : Γ → is_product_function g r ℚ) : Submodule ℚ (Γ → ℚ) where
  carrier := {f | ∃ ν : Γ → is_product_function g r ℚ →ₗ[ℚ] ℚ, (∀ x, (fun γ => ν γ x) ∈ coeff_existence_over_K π) ∧
    ∃ n ∈ coeff_existence_over_K π, ∀ γ, f γ = ν γ (b γ) + n γ}
  zero_mem' := ⟨0, fun _ => constant_function_in_von_mangoldt_set 0, 0, zero_mem _, fun _ => by simp⟩
  add_mem' := fun ⟨ν, h1, n, h2, h3⟩ ⟨ν', h_coeff_eq_15, n', h2', h_g3_fixed⟩ =>
    ⟨ν + ν', fun x => int_matrix_to_rat_add (h1 x) (h_coeff_eq_15 x), n + n', add_mem h2 h2', fun γ => by
      simp only [Pi.add_apply, LinearMap.add_apply, h3, h_g3_fixed]; ring⟩
  smul_mem' := fun a _ ⟨ν, h1, n, h2, h3⟩ =>
    ⟨a • ν, fun x => int_matrix_to_rat_mul_galois_matrix_arithmetic (constant_function_in_von_mangoldt_set a) (h1 x), a • n, (coeff_existence_over_K π).smul_mem h2 a, fun γ => by
      simp only [Pi.smul_apply, LinearMap.smul_apply, h3, smul_add]⟩
end

theorem degree_2 : cocycle_vanishing := by
  intro g r Γ _ π b c B L A l q μ m hl hq hμ hm h
  have hy : ∀ δ, LT_condition_structure π fun γ => coord_is_special ℚ (π γ) * b δ := fun δ => scalar_matrix_has_entries_in_von_mangoldt_set.mul (constant_matrix_has_entries_in_von_mangoldt_set _)
  let mm : (Fin r × Fin r) ⊕ (fin_g_coproduct g × Fin r) × (fin_g_coproduct g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => l γ (single a.1 a.2 1)) fun a γ => q γ (single a.1.1 a.1.2 1) (single a.2.1 a.2.2 1)
  let tt : (Fin r × Fin r) ⊕ (fin_g_coproduct g × Fin r) × (fin_g_coproduct g × Fin r) → Γ → ℚ :=
    Sum.elim (fun a γ => c γ a.1 a.2) fun a γ => b γ a.1.1 a.1.2 * b γ a.2.1 a.2.2
  have e : ∀ γ δ, ∑ a, mm a δ * tt a γ = l δ (c γ) + q δ (b γ) (b γ) := fun γ δ => by
    rw [Fintype.sum_sum_type, eval_zero_one_eq_sum (l δ), eval_zero_one_eq_sum (q δ), LinearMap.sum_apply,
      Fintype.sum_prod_type (α₁ := fin_g_coproduct g × Fin r)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [LinearMap.smul_apply, eval_zero_one_eq_sum (q δ _), Finset.smul_sum]
    exact Finset.sum_congr rfl fun a' _ => by simp only [mm, tt, Sum.elim_inr, smul_eq_mul]; ring
  have k : ∀ δ, (∀ S ∈ L, l δ S = 0) ∧ ∀ x ∈ B, q δ x x = 0 := by
    intro δ
    obtain ⟨ν, h1, n, h2, h3⟩ := submodule_shift_invariance_symmetric_maps_and_von_mangoldt_structure g Γ π (height_bound_implications π b) _ mm tt
      (fun f hf _ ⟨ν, h1, n, h2, h3⟩ => ⟨fun γ => f γ • ν γ, fun x => int_matrix_to_rat_mul_galois_matrix_arithmetic hf (h1 x), f * n, mul_mem hf h2,
        fun γ => by simp only [Pi.mul_apply, LinearMap.smul_apply, h3, smul_eq_mul, mul_add]⟩)
      (fun _ ⟨ν, h1, n, h2, h3⟩ δ => ⟨fun γ => ν (γ * δ), fun x => von_mangoldt_right_translation (h1 x) δ, _,
        int_matrix_to_rat_add ((hy δ).height_bind_le (μ := fun γ => ν (γ * δ)) fun x => von_mangoldt_right_translation (h1 x) δ) (von_mangoldt_right_translation h2 δ), fun γ => by
          simp only [h3, A.cocycle_property.big_o_mul_continuous_at, map_add, add_assoc]⟩)
      (by
        rintro (a | a)
        · refine ⟨hl _, fun δ => ⟨fun γ => (2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ
            (bilinear_form_from_column ℚ).flip (coord_is_special ℚ (π γ) * b δ), fun x => (hy δ).linear_combination_of_evaluations ((2⁻¹ : ℚ) • entryLinearMap ℚ ℚ a.1 a.2 ∘ₗ bilinear_form_from_column ℚ x),
            _, constant_function_in_von_mangoldt_set (c δ a.1 a.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inl, A.cocycle_property.sandwich_mul_distrib, Matrix.add_apply, Matrix.smul_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, LinearMap.flip_apply, equals_symmetric_maps_and_von_mangoldt_structure, entryLinearMap_apply]
          ring
        · refine ⟨hq _ _, fun δ => ⟨fun γ => (coord_is_special ℚ (π γ) * b δ) a.2.1 a.2.2 • entryLinearMap ℚ ℚ a.1.1 a.1.2 +
            (coord_is_special ℚ (π γ) * b δ) a.1.1 a.1.2 • entryLinearMap ℚ ℚ a.2.1 a.2.2,
            fun x => int_matrix_to_rat_add (int_matrix_to_rat_mul_galois_matrix_arithmetic (hy δ _ _) (constant_function_in_von_mangoldt_set _)) (int_matrix_to_rat_mul_galois_matrix_arithmetic (hy δ _ _) (constant_function_in_von_mangoldt_set _)),
            _, int_matrix_to_rat_mul_galois_matrix_arithmetic (hy δ a.1.1 a.1.2) (hy δ a.2.1 a.2.2), fun γ => ?_⟩⟩
          simp only [tt, Sum.elim_inr, A.cocycle_property.big_o_mul_continuous_at, Matrix.add_apply, LinearMap.smul_apply, LinearMap.add_apply,
            entryLinearMap_apply, smul_eq_mul]
          ring)
      ⟨-μ, fun x => neg_mem (hμ x), -m, neg_mem hm, fun γ => by
        simp only [e, Pi.neg_apply, LinearMap.neg_apply]; linarith [h γ]⟩ δ
    exact ad_h_eigenvalue_two A _ _ h1 h2 fun γ => by rw [← e, ← h3]
  have h1 : ∀ γ, μ γ (b γ) = -m γ := fun γ => by
    have := h γ
    rw [(k γ).1 _ (A.mem γ).2, (k γ).2 _ (A.mem γ).1] at this
    linarith
  have h2 := dot_product_bounded_by_one A hμ (ad_mulvec_z_pair (neg_mem hm) h1)
  exact fun γ => ⟨(k γ).1, fun x hx => ⟨(k γ).2 x hx, h2 γ x hx⟩, by
    rw [← neg_eq_zero, ← h1, h2 γ _ (A.mem γ).1]⟩

theorem representation_implies_submodule_invariance_thm : representation_implies_submodule_invariance := fun _ => submodule_shift_invariance_symmetric_maps_and_von_mangoldt_structure
theorem transcendence_degree_from_witness : cocycle_vanishing_hypotheses := fun _ _ => degree_2

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
