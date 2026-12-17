module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private lemma mem_ideal_iff_vanishes_on_all_points (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :
    P ∈ evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ M σ ε ↔
      ∀ z, eval (fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P = 0 := by
  rw [evaluation_ideal_gaussian_theta_transformations_4, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ :=
    RingHom.ext fun _ => rfl
  have h := RingHom.congr_fun (comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)) P
  rw [hc] at h
  have h' : (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
      (fun c z => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P) z =
        eval (fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)) P := h
  rw [Pi.zero_apply, h']

private lemma ideal_membership_simplified (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :
    P ∈ evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) ↔
      ∀ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
  rw [mem_ideal_iff_vanishes_on_all_points]
  simp only [one_mul, Equiv.refl_apply]

private lemma ring_hom_commutes_with_eval_gaussian_theta_transformations (φ : ℂ →+* ℂ) (x : derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :
    φ (eval x P) = eval (fun c => φ (x c)) (P.map φ) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem main_implication_g_positive_gaussian_theta_transformations_3 : main_implication_g_positive_gaussian_theta_transformations_2 := by
  intro hhom hprime trans_degree_exact pair_eq_p h_prime_cond g M hM hg hM2 h_extra_55 last_component_3 φ k hk hφ σ hσ τ hτ
  obtain ⟨τ', κ, hτ', h_ideal_membership_6, existence_special_eigenvector⟩ := last_component_3 φ k hk hφ σ hσ τ hτ
  set ε : derivation_rank_kernel_structure g M → ℂ := twisting_factor M k
  have mv_poly_prop_2 : ∀ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      (∀ z, eval (fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z (σ c)) (P.map (φ : ℂ →+* ℂ)) = 0) →
        ∀ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0 := by
    intro P hP z
    obtain ⟨r, z', h_log_deriv_eq⟩ := existence_special_eigenvector z
    have h0 := hhom g M τ' σ ε hg hM hτ' (P.map (φ : ℂ →+* ℂ)) hP r z'
    rw [← h_log_deriv_eq] at h0
    have h1 : (φ : ℂ →+* ℂ) (eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P) = 0 := by
      rw [ring_hom_commutes_with_eval_gaussian_theta_transformations]
      exact h0
    exact (map_eq_zero_iff (φ : ℂ →+* ℂ) φ.injective).1 h1
  refine ⟨τ', κ, hτ', h_ideal_membership_6, fun P => ⟨?_, mv_poly_prop_2 P⟩⟩
  set I := evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ M (Equiv.refl _) (fun _ => 1) with hI
  set J := evaluation_ideal_gaussian_theta_transformations_4 ℂ (RingHom.id ℂ) τ' M σ ε
  have hJI : J ≤ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I := by
    intro Q hQ
    have h_map_symm_comp : (Q.map (φ.symm : ℂ →+* ℂ)).map (φ : ℂ →+* ℂ) = Q := by
      rw [MvPolynomial.map_map]
      have : (φ : ℂ →+* ℂ).comp (φ.symm : ℂ →+* ℂ) = RingHom.id ℂ :=
        RingHom.ext fun a => φ.apply_symm_apply a
      rw [this, MvPolynomial.map_id]
    have hmem : Q.map (φ.symm : ℂ →+* ℂ) ∈ I := by
      rw [hI, ideal_membership_simplified]
      apply mv_poly_prop_2
      rw [h_map_symm_comp]
      exact (mem_ideal_iff_vanishes_on_all_points τ' σ ε Q).1 hQ
    rw [← h_map_symm_comp]
    exact Ideal.mem_map_of_mem _ hmem
  have hIp : I.IsPrime := hprime g M τ (Equiv.refl _) (fun _ => 1) hτ
  have h_not_le_2 : J.IsPrime := hprime g M τ' σ ε hτ'
  have h_mapped_is_prime : (Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I).IsPrime := by
    have := Ideal.map_isPrime_of_equiv (MvPolynomial.mapEquiv (derivation_rank_kernel_structure g M) φ) (I := I)
    exact this
  have hind := h_prime_cond (derivation_rank_kernel_structure g M) φ I (g + 1)
    (trans_degree_exact g M τ (Equiv.refl _) (fun _ => 1) hg hM2 h_extra_55 hτ (fun _ => one_ne_zero)).1
  have hnot := (trans_degree_exact g M τ' σ ε hg hM2 h_extra_55 hτ' (fun c => Complex.exp_ne_zero _)).2
  have heq : J = Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
    pair_eq_p (derivation_rank_kernel_structure g M) J _ (g + 1) h_not_le_2 h_mapped_is_prime hJI hind hnot
  intro hP
  have local_hyp_2 : P ∈ I := by
    rw [hI, ideal_membership_simplified]
    exact hP
  have hPJ : P.map (φ : ℂ →+* ℂ) ∈ J := by
    rw [heq]
    exact Ideal.mem_map_of_mem _ local_hyp_2
  exact (mem_ideal_iff_vanishes_on_all_points τ' σ ε _).1 hPJ

end bounded_height_framework_2.gaussian_theta_transformations
