import Proofs.witt_poly_coefficient

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private def map_coeffs_via_linear {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem map_coeffs_coeff_lemma {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (map_coeffs_via_linear L G).coeff b = L (G.coeff b) := rfl

private theorem aeval_commutes_with_linear_map_witt_vector_valuation_filtration_3 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (map_coeffs_via_linear L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : map_coeffs_via_linear L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [map_coeffs_coeff_lemma, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : map_coeffs_via_linear L (f + g) = map_coeffs_via_linear L f + map_coeffs_via_linear L g := by
      ext b
      simp only [map_coeffs_coeff_lemma, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem witt_vector_addition_map_compat {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (computable_with_exp_bound R fun _ : ι => m + 1)) + teichm_ller_lift p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (computable_with_exp_bound ℤ fun _ : ι => m + 1)) + teichm_ller_lift p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [teichm_ller_lift, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def witt_vector_coeff_extract {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : computable_with_exp_bound ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (computable_with_exp_bound ℤ fun _ : ι => m + 1)) + teichm_ller_lift p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem witt_vector_eval_as_aeval {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : computable_with_exp_bound R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (computable_with_exp_bound R fun _ : ι => m + 1)) + teichm_ller_lift p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (witt_vector_coeff_extract p m a v)) G := by
  simp only [ev, witt_vector_addition_map_compat (R := R), WittVector.map_coeff]
  rfl

theorem coefficients_in_submodule_criterion_instance : coefficients_in_submodule_criterion := by
  intro h_intro_var_8 h_vanishing_criterion p _ m B d K A ι _ _ _ _ _ Z G hB hd ideal_restriction_norm_bound h_intro_var_43 γ
  by_contra hγ
  obtain ⟨L, hL, morphism_evaluation_at_points⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have h_intro_29 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [morphism_evaluation_at_points, Submodule.mem_bot] at this
  let f : computable_with_exp_bound K fun _ : ι => m + 1 := map_coeffs_via_linear L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := map_coeffs_coeff_lemma L G
  have key := h_intro_var_8 h_vanishing_criterion p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply ideal_restriction_norm_bound
    intro h_in_span_5
    exact (mem_support_iff.mp hb) (by rw [hcoeff, h_intro_29 _ h_in_span_5])
  · intro a ha c hc
    apply h_intro_var_43 a ha c
    intro h_intro_36
    rw [mem_support_iff, witt_vector_eval_as_aeval, aeval_commutes_with_linear_map_witt_vector_valuation_filtration_3, ← witt_vector_eval_as_aeval] at hc
    exact hc (h_intro_29 _ h_intro_36)

end bounded_height_framework_2.witt_vector_valuation_filtration
