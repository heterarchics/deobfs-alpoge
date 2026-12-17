import Proofs.polynomial_system_height

section

noncomputable section
namespace bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem rename_commutes_with_aeval_polynomial_specialize_rename_compat (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem specialize_eval2_compat (f : S →+* T) (c : γ → S) (y : α → T) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval₂ f y (multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P) = multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (f ∘ c) y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize, multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]; exact map_intCast (eval₂Hom f y) a
  | add P Q hP hQ => simp_all [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize, multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize, multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

theorem specialize_eval_compat (c : γ → S) (y : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    eval y (multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P) = multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c y P := by
  exact specialize_eval2_compat (RingHom.id S) c y P

theorem specialize_map_compat_polynomial_specialize_rename_compat_2 (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P) = multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize]
  | add P Q hP hQ => simp_all [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize]

theorem map_rename_eq_rename_map (f : S →+* T) (c : γ → S) (x : α → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    f (multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c x P) = multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (f ∘ c) (f ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  | add P Q hP hQ => simp_all [multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [multivariate_polynomial_homogeneous.mv_polynomial_eval_hom_multivariate_polynomial_homogeneous]

theorem specialize_rename_compat (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (rename (Sum.map id k) P) = rename k (multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P) := by
  simp only [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize, aeval_rename, rename_commutes_with_aeval_polynomial_specialize_rename_compat]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem specialize_rename_inr_compat {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize]
  | add P Q hP hQ => simp_all [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize]
  | mul_X P i hP => simp_all [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize]

end Substitution

section entropy_method_data
variable {γ α β σ μ R : Type} [CommRing R]

def system_polynomial_construction (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem specialize_system_compat (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (system_polynomial_construction den num e u a E mon q) =
      multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction (multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c den) (fun l => multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ, multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (X (Sum.inr v) : MvPolynomial (γ ⊕ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) ℤ) = X v := fun v => by
    simp [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) ℤ, multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (P - Q) = multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P - multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c Q :=
    fun P Q => map_sub _ P Q
  have bound_add_diophantine_approximation_bounds_7 : ∀ P Q : MvPolynomial (γ ⊕ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) ℤ, multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (P + Q) = multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P + multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) ℤ, multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (P * Q) = multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P * multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c Q :=
    fun P Q => map_mul _ P Q
  have house_pow_le_pow_house : ∀ (P : MvPolynomial (γ ⊕ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) ℤ) (m : ℕ), multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c (P ^ m) = multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [system_polynomial_construction, multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction, hsub, hmul, hX, specialize_rename_compat]
  · cases b <;> simp only [system_polynomial_construction, multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction, hsub, hmul, house_pow_le_pow_house, hX, specialize_rename_compat]
  · simp only [system_polynomial_construction, multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction, hsub, bound_add_diophantine_approximation_bounds_7, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ) = Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      specialize_rename_inr_compat]
    simp

def combined_evaluation_map_polynomial_specialize_rename_compat (z : α ⊕ β → R) (ζ G U w : R) (t : μ → R) (v : μ → μ → R) (y : μ → R) : multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.variable_index_type_height_function_properties α β μ → R
  | .inl l => z l
  | .inr (.inl j) => ![ζ, G, U, w] j
  | .inr (.inr (.inl b)) => t b
  | .inr (.inr (.inr (b, i, false))) => v b i
  | .inr (.inr (.inr (b, i, true))) => t b * y i + w * v b i

theorem evaluation_vanishing_property (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) (z : α ⊕ β → R) (ζ w : R) (t : μ → R) (v : μ → μ → R)
    (hrel : ∀ l, eval (z ∘ Sum.inl) den * z (.inr l) = eval (z ∘ Sum.inl) (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    eval (combined_evaluation_map_polynomial_specialize_rename_compat z ζ (ζ * eval (z ∘ Sum.inl) den) (z (.inl u) ^ a * (ζ * eval (z ∘ Sum.inl) den) ^ E) w t v
      (fun i => eval (fun s => z (.inl (e s))) (monomial (mon i) 1))) (multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction den num e u a E mon q) = 0 := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction, map_sub, map_mul, eval_rename, eval_X]
    rw [sub_eq_zero]
    exact hrel l
  · cases b <;> simp [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction, eval_rename, combined_evaluation_map_polynomial_specialize_rename_compat, Function.comp_def]
  · simp [multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer.polynomial_system_construction, eval_rename, combined_evaluation_map_polynomial_specialize_rename_compat, Function.comp_def]

end entropy_method_data

end bounded_height_framework.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat
