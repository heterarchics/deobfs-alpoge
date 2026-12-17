module
public import Proofs.vanishing_ideal_degree_bound

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open MvPolynomial

private theorem homogeneous_polynomial_approximation_descent_data_frobenius_lifting {R K σ : Type} [CommRing R] [CommRing K]
    [Algebra R K] {x : σ → Kˣ} {c : σ} {v : K} (boolean_component_weight : v ∈ ratio_subalgebra_descent_data_frobenius_lifting R x c) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ H : MvPolynomial σ R,
      H.IsHomogeneous N ∧ aeval (fun a => (x a : K)) H = (x c : K) ^ N * v := by
  induction boolean_component_weight using Algebra.adjoin_induction with
  | mem v boolean_component_weight =>
    obtain ⟨a, rfl⟩ := boolean_component_weight
    refine ⟨1, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    refine ⟨X a * X c ^ k, (isHomogeneous_X R a).mul (isHomogeneous_X_pow c k), ?_⟩
    have h := (x c).mul_inv
    simp only [map_mul, map_pow, aeval_X, Units.val_mul]
    linear_combination (-((x a : K) * (x c : K) ^ k)) * h
  | algebraMap r =>
    refine ⟨0, fun N _ => ⟨C r * X c ^ N, isHomogeneous_C_mul_X_pow r c N, ?_⟩⟩
    rw [map_mul, map_pow, aeval_X, aeval_C, mul_comm]
  | add u w _ _ hu hw =>
    obtain ⟨N₁, h₁⟩ := hu
    obtain ⟨N₂, h₂⟩ := hw
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨H₁, hH₁, e₁⟩ := h₁ N (le_of_max_le_left hN)
    obtain ⟨H₂, hH₂, e₂⟩ := h₂ N (le_of_max_le_right hN)
    exact ⟨H₁ + H₂, hH₁.add hH₂, by rw [map_add, e₁, e₂, mul_add]⟩
  | mul u w _ _ hu hw =>
    obtain ⟨N₁, h₁⟩ := hu
    obtain ⟨N₂, h₂⟩ := hw
    refine ⟨N₁ + N₂, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    obtain ⟨H₁, hH₁, e₁⟩ := h₁ N₁ le_rfl
    obtain ⟨H₂, hH₂, e₂⟩ := h₂ (N₂ + k) (Nat.le_add_right _ _)
    refine ⟨H₁ * H₂, by simpa only [add_assoc] using hH₁.mul hH₂, ?_⟩
    rw [map_mul, e₁, e₂]
    ring

private theorem product_of_mul_left_maps {R A C : Type} [CommRing R] [CommRing A] [Algebra R A]
    [LinearOrder C] (t : C → A) (J : Finset C) :
    hahn_series_homogeneous.ordered_product_endomorphism (fun c => LinearMap.mulLeft R (t c)) J =
      LinearMap.mulLeft R (((J.sort (· ≤ ·)).map t).prod) := by
  rw [hahn_series_homogeneous.ordered_product_endomorphism]
  induction J.sort (· ≤ ·) with
  | nil => simp [Module.End.one_eq_id]
  | cons a l ih => simp [ih, LinearMap.mulLeft_mul, Module.End.mul_eq_comp]

theorem homogeneous_preimage_property_descent_data_frobenius_lifting_2 : homogeneous_preimage_property_descent_data_frobenius_lifting_3 := by
  classical
  intro R K ι _ _ _ _ _ _ 𝔞 x m hx hV z hz
  choose N₀ hN₀ using fun c => homogeneous_polynomial_approximation_descent_data_frobenius_lifting (hz c)
  set N := ∑ c, N₀ c
  have hG : ∀ c, ∃ H : MvPolynomial ι R,
      H.IsHomogeneous (m + N) ∧ aeval (fun a => (x a : K)) H = (x c : K) ^ N * z := by
    intro c
    obtain ⟨H, hH, e⟩ := hN₀ c (m + N)
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
        (Nat.le_add_left _ _))
    refine ⟨H, hH, e.trans ?_⟩
    have h : ((x c : K) * ((x c)⁻¹ : Kˣ)) ^ m = 1 := by rw [Units.mul_inv, one_pow]
    linear_combination ((x c : K) ^ N * z) * h
  choose G h_extra_prop scaled_denominator_result using hG
  let ev : MvPolynomial ι R ⧸ 𝔞 →+* K :=
    Ideal.Quotient.lift 𝔞 (aeval fun a => (x a : K)).toRingHom hx.aeval_eq_zero
  have relate_eigenvalues_W (p : MvPolynomial ι R) : ev (Ideal.Quotient.mk 𝔞 p) = aeval (fun a => (x a : K)) p :=
    Ideal.Quotient.lift_mk _ _ _
  let sum_over_subset : Finset ι → MvPolynomial ι R := fun I => ∑ a ∈ I, G a
  have h_is_homogeneous_4 (I : Finset ι) : (sum_over_subset I).IsHomogeneous (m + N) :=
    IsHomogeneous.sum _ _ _ fun a _ => h_extra_prop a
  have hmem : ∀ I : Finset ι, I.card = 1 → Ideal.Quotient.mk 𝔞 (sum_over_subset I) ∈
      LinearMap.range ((Ideal.Quotient.mkₐ R 𝔞).toLinearMap ∘ₗ
        (homogeneousSubmodule ι R (m + 1 * N)).subtype) :=
    fun I _ => ⟨⟨sum_over_subset I, by rw [one_mul, mem_homogeneousSubmodule]; exact h_is_homogeneous_4 I⟩, rfl⟩
  let y : ι → Module.End R (MvPolynomial ι R ⧸ 𝔞) :=
    fun c => LinearMap.mulLeft R (Ideal.Quotient.mk 𝔞 (X c))
  let poly_map : Finset ι → MvPolynomial ι R := fun J =>
    ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (X j ^ N * sum_over_subset (J.erase j))
  have h_finset_prop (J : Finset ι) :
      hahn_series_homogeneous.alternating_sum_operator y N (fun I => Ideal.Quotient.mk 𝔞 (sum_over_subset I)) J =
        Ideal.Quotient.mk 𝔞 (poly_map J) := by
    simp [y, poly_map, hahn_series_homogeneous.alternating_sum_operator, LinearMap.pow_mulLeft, map_sum]
  have h_lift_preserves_pair (a b : ι) (hab : a < b) : aeval (fun a => (x a : K)) (poly_map {a, b}) = 0 := by
    simp [poly_map, sum_over_subset, Finset.sum_pair hab.ne, scaled_denominator_result, Finset.filter_insert,
      Finset.filter_singleton, hab, hab.not_gt, hab.ne, hab.ne']
    ring
  have h_bound_103 (J : Finset ι) (left_kernel_of_one_minus_eps : J.card = 1 + 1) : ∃ N', (hahn_series_homogeneous.ordered_product_endomorphism y J ^ N')
      (hahn_series_homogeneous.alternating_sum_operator y N (fun I => Ideal.Quotient.mk 𝔞 (sum_over_subset I)) J) = 0 := by
    have hF : (poly_map J).IsHomogeneous (N + (m + N)) := IsHomogeneous.sum _ _ _ fun j _ =>
      (mem_homogeneousSubmodule _ _).1 (zsmul_mem ((mem_homogeneousSubmodule _ _).2
        ((isHomogeneous_X_pow j N).mul (h_is_homogeneous_4 _))) _)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 left_kernel_of_one_minus_eps
    have hF0 : aeval (fun a => (x a : K)) (poly_map {a, b}) = 0 := by
      rcases hab.lt_or_gt with h | h
      · exact h_lift_preserves_pair a b h
      · rw [Finset.pair_comm]
        exact h_lift_preserves_pair b a h
    obtain ⟨k, hk⟩ := hx.power_transfer_between_sets _ _ hF hF0 a
    refine ⟨k, ?_⟩
    obtain ⟨u, hu⟩ := List.dvd_prod (List.mem_map_of_mem (f := fun c => Ideal.Quotient.mk 𝔞 (X c))
      ((Finset.mem_sort (r := (· ≤ ·))).2 (Finset.mem_insert_self a {b})))
    rw [h_finset_prop, product_of_mul_left_maps, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, hu, mul_pow,
      mul_right_comm, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hk, zero_mul]
  obtain ⟨N', b, hb, quotient_lift_witness⟩ := hV N (fun I => Ideal.Quotient.mk 𝔞 (sum_over_subset I)) hmem h_bound_103
  obtain ⟨⟨G₀, hG₀⟩, e₀⟩ := hb ∅ (by simp)
  have e : Ideal.Quotient.mk 𝔞 G₀ = b ∅ := e₀
  obtain ⟨a⟩ := ‹Nonempty ι›
  have key : (x a : K) ^ N' * ((x a : K) ^ N * z) =
      (x a : K) ^ (N + N') * aeval (fun a => (x a : K)) G₀ := by
    simpa [product_of_mul_left_maps, hahn_series_homogeneous.alternating_sum_operator, LinearMap.pow_mulLeft, ← e, relate_eigenvalues_W, sum_over_subset, scaled_denominator_result,
      Finset.filter_singleton] using congrArg ev (quotient_lift_witness {a} (Finset.card_singleton a))
  refine ⟨G₀, by simpa [mem_homogeneousSubmodule] using hG₀, ?_⟩
  exact ((x a).isUnit.pow (N + N')).mul_left_cancel (by rw [← key]; ring)

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
