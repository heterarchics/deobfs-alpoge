import Proofs.localized_subalgebra_jacobian
import Proofs.submodule_power_factorization

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.module_membership_psi.C
open IntermediateField transcendence_bounded_freeness.dual_pair_separation.J Submodule derivation_approximation_framework derivation_approximation_framework.valuation_approximation_main.degree_bound_structure
open Set (range)
variable {k F K S β σ κ ι : Type} [Field k] [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [IsScalarTower F K S] {Ψ : ℕ → ℕ → Submodule F S}
  (one : 1 ∈ Ψ 0 0) (mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d'))
theorem rational_expression_rearrangement {Ξ : S} (z : Ξ ≠ 0) (n : ℕ) (s₀ s₁ ρ l t X v P J H Θ : S) : (s₀ * (ρ * Ξ * (X * (l * t) * X * v))) ^ (n + 1) * P * J / (s₁ * (Ξ * H)) / Θ =
    s₀ ^ (n + 1) / s₁ * ((ρ * Ξ) ^ n * ρ * (H⁻¹ * (P * (J / Θ)) * (l * X ^ 2) ^ (n + 1) * v ^ (n + 1)) * t ^ (n + 1)) := by
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination s₀ ^ (n + 1) * s₁⁻¹ * ((ρ * Ξ) ^ n * ρ * (H⁻¹ * (P * (J * Θ⁻¹)) * (l * X ^ 2) ^ (n + 1) * v ^ (n + 1)) * t ^ (n + 1)) * mul_inv_cancel₀ z
include one mul
omit [Algebra F K] [IsScalarTower F K S] in
theorem power_2 {a : S} {c d : ℕ} (p : a ∈ Ψ c d) (n : ℕ) : a ^ n ∈ Ψ (n * c) (n * d) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [_root_.pow_succ, add_one_mul, add_one_mul]
    exact mul _ _ _ _ (mul_mem_mul ih p)
variable [Fintype σ] {ξ : σ → S} {x : ι → K}
theorem is_scalar_tower_map {q m lam W : ℕ} {X L : Fin q → K} {a : K} {G : Submodule F K} (o : 1 ∈ range x) (hx : ∀ i, algebraMap K S (x i) ∈ Ψ 0 1) (h_zero_smul : ∀ i, L i ≠ 0)
    (st : ∀ i ρ c d e, (∀ v ∈ span F (range x) ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) →
      ∀ v ∈ span F (range x) ^ e, ρ * algebraMap K S (L i * X i ^ 2 * v) ∈ Ψ (c + 1) d) (hg : ∀ i, ∀ f ∈ G, X i / L i ^ m * f ∈ span F (range x))
    (block_to_move_alt : ∀ c, ∃ e, span F (range x) ^ (c + e) ≤ span F (range (X ^ c)) * span F (range x) ^ e) (main_bounded_result : ∀ B ≤ W, algebraMap K S a * (∏ i, ξ i) ^ B ∈ Ψ (lam * W) 0) :
    ∃ d, ∀ J, ∀ g ∈ G ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d := by
  rcases W.eq_zero_or_pos with rfl | trivial_type_class
  · refine ⟨0, fun J g h => ?_⟩
    rw [zero_mul, _root_.pow_zero] at h
    obtain ⟨t, rfl⟩ := mem_one.1 h
    rw [mul_comm (a ^ _), map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def, map_pow]
    simpa using smul_mem _ t (power_2 one mul (main_bounded_result 0 le_rfl) (m * J))
  have o' : 1 ∈ span F (range x) := subset_span o
  have z : ∀ c, span F (range x) ^ c ≤ (Ψ 0 c).comap (IsScalarTower.toAlgHom F K S).toLinearMap := fun c => by
    induction c with
    | zero => rw [_root_.pow_zero]; exact one_le.2 (show algebraMap K S 1 ∈ Ψ 0 0 by rw [map_one]; exact one)
    | succ c ih =>
      rw [_root_.pow_succ]
      refine mul_le.2 fun u hu v fatou_component => ?_
      have a2 : algebraMap K S v ∈ Ψ 0 1 := (span_le (p := (Ψ 0 1).comap (IsScalarTower.toAlgHom F K S).toLinearMap)).2 (Set.range_subset_iff.2 hx) fatou_component
      change algebraMap K S (u * v) ∈ Ψ (0 + 0) (c + 1)
      rw [map_mul]
      exact mul 0 c 0 1 (mul_mem_mul (ih hu) a2)
  generalize span F (range x) = V at *
  generalize ∏ i, ξ i = Ξ at *
  have it : ∀ i d e n ρ c, (∀ B ≤ n, ∀ v ∈ V ^ (e + 2 * n), ρ * Ξ ^ B * algebraMap K S v ∈ Ψ c d) → ∀ v ∈ V ^ e, ρ * algebraMap K S ((L i * X i ^ 2) ^ n * v) ∈ Ψ (c + n) d := fun i d e n => by
    induction n with
    | zero => exact fun ρ c h v m => by simpa using h 0 le_rfl v m
    | succ n ih =>
      intro ρ c h v m
      have := ih (ρ * algebraMap K S (L i * X i ^ 2)) (c + 1) (fun B p u r => by
        rw [mul_right_comm ρ, mul_assoc, ← map_mul]
        exact st i _ c d _ (fun u r => ⟨h B (p.trans n.le_succ) u r, by rw [mul_assoc ρ, ← _root_.pow_succ]; exact h (B + 1) (Nat.succ_le_succ p) u r⟩) u r) v m
      rwa [mul_assoc, ← map_mul, ← mul_assoc, ← _root_.pow_succ', add_right_comm] at this
  have component_eval_map : ∀ d i (ρ : K) c e, (∀ v ∈ (V ^ W) ^ (e + 2), algebraMap K S (ρ * v) ∈ Ψ c d) → ∀ v ∈ (V ^ W) ^ e,
      algebraMap K S (ρ * a * L i ^ W * (X i ^ W) ^ 2 * v) ∈ Ψ (c + (lam * W + W)) d := fun d i ρ c e h v fatou_component => by
    rw [← pow_mul] at h fatou_component
    have := it i d (W * e) W (algebraMap K S (ρ * a)) (c + lam * W) (fun B p u r => by
      have := mul _ _ _ _ (mul_mem_mul (h u (by rwa [mul_add, mul_comm W 2])) (main_bounded_result B p))
      rwa [map_mul, mul_right_comm, ← mul_assoc, ← map_mul] at this) v fatou_component
    rwa [← map_mul, add_assoc, show ρ * a * ((L i * X i ^ 2) ^ W * v) = ρ * a * L i ^ W * (X i ^ W) ^ 2 * v by ring] at this
  have color_branch_selection : ∀ T, ∃ N, (V ^ W) ^ (T + N) ≤ span F (range ((X ^ W) ^ T)) * (V ^ W) ^ N := fun T => (block_to_move_alt (W * T)).imp fun N p => by
    obtain ⟨N', hN⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left N trivial_type_class)
    rw [← pow_mul V, ← pow_mul V, ← pow_mul X, mul_add W, hN, ← add_assoc, pow_add V _ N', pow_add V N, ← mul_assoc]
    exact mul_le_mul' p le_rfl
  have hw : ∀ i, ∀ f ∈ G ^ W, X i ^ W / (L i ^ W) ^ m * f ∈ V ^ W := fun i f p => by
    have := submodule_power_factorization_decomposition.power_2 (hg i) W f p
    rwa [div_pow, pow_right_comm] at this
  obtain ⟨N, block_to_move_alt⟩ := color_branch_selection (2 * (m * 1) + 1 + 0 * m)
  obtain ⟨d, h0⟩ : ∃ d, (V ^ W) ^ (2 * (m * 1) + 1 + 0 * m + N) ≤ (Ψ 0 d).comap (IsScalarTower.toAlgHom F K S).toLinearMap := ⟨_, (pow_mul V _ _).ge.trans (z _)⟩
  refine ⟨d, fun J g h => ?_⟩
  have := submodule_power_factorization_decomposition.combined_construction (fun c => (Ψ c d).comap (IsScalarTower.toAlgHom F K S).toLinearMap) (V := V ^ W) (G := G ^ W) (X := X ^ W) (E := fun _ => a)
    (L := L ^ W) (a := a) (p := 2) (q := lam * W + W) (m := m) (W := 1) (r := 0) (N := N) (component_eval_map d) (fun i => pow_ne_zero W (h_zero_smul i)) hw
    (fun i => ⟨1, one_le.1 (_root_.pow_zero _).ge, by rw [_root_.pow_zero, pow_one]⟩) block_to_move_alt h0 J g (by rwa [one_mul, ← pow_mul]) 1
    (by simpa only [one_pow] using pow_mem_pow _ (pow_mem_pow V o' W) (2 * (m * 1) + 1 + 0 * m + N))
  rw [show (lam * W + W) * m * 1 * J = (lam + 1) * m * W * J by ring, mul_one] at this
  exact this
variable [Fintype β] [DecidableEq β] [DecidableEq σ] [Fintype κ] [DecidableEq κ] [Algebra k S] [CharZero k] [Algebra k F] [Algebra k K] [IsScalarTower k F K] [IsScalarTower k K S]
  {s : β → F} {y : κ → K} {D : κ → Derivation F K K} {Δ : β ⊕ σ ⊕ κ → Derivation k S S} (tb : IsTranscendenceBasis k s) (f : tangent_space_structure y D)
  (g : tangent_space_structure (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ) {Θ : K}
  (ext : ∀ (v : β ⊕ σ ⊕ κ → S) (P : MvPolynomial (β ⊕ σ ⊕ κ) k) g n r c c' d, wronskian_det_derivation_valuation_bounds_6 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * (wronskian_det_derivation_valuation_bounds_6 Δ v / ∏ i, v i) / algebraMap K S Θ ∈ Ψ c' (r * d) → g * (wronskian_det_derivation_valuation_bounds_6 Δ v / ∏ i, v i) / algebraMap K S Θ ∈ Ψ (c + 1) d)
include tb f g ext
theorem borel_step {V : Submodule F K} (hV : ∀ i, x i ∈ V) (o : 1 ∈ range x) (top : adjoin F (range x) = ⊤) {X l t : K} (schwarz_form_and_metric_smoothness : X ≠ 0) (hX : X ∈ V) (hl : X * l ∈ V) {w B : ℕ}
    (ht : algebraMap K S t ∈ Ψ w 0) (hε : X * (l * t) ∈ V) {h : κ → K} (hh : ∀ i, X * (l ^ B * h i) ∈ V ∧ X * (l ^ B / h i) ∈ V) (eisenstein_lambert_series : wronskian_det_derivation_valuation_bounds_6 D h ≠ 0) (ρ : S) (c d e : ℕ)
    (hρ : ∀ v ∈ V ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) (v : K) (fatou_component : v ∈ V ^ e) :
    ρ * algebraMap K S (l * t * (wronskian_det_derivation_valuation_bounds_6 D h / ∏ i, h i) / Θ * X ^ 2 * v) ∈ Ψ (c + 1) d := by
  have := char_zero_extension k F
  have joint_filter : ∀ (t : F) {a c d}, a ∈ Ψ c d → algebraMap F S t * a ∈ Ψ c d := fun t a _ _ p => Algebra.smul_def t a ▸ smul_mem _ t p
  have flat_energy : ∀ n : ℕ, ∀ v ∈ V ^ ((n + 1) * (e + 2)), (ρ * ∏ i, ξ i) ^ n * ρ * algebraMap K S v ∈ Ψ ((n + 1) * c) ((n + 1) * d) := fun n => by
    induction n with
    | zero => simpa using fun v m => (hρ v m).1
    | succ n ih =>
      intro v m
      rw [add_one_mul, pow_add] at m
      rw [add_one_mul _ c, add_one_mul _ d]
      refine Submodule.mul_induction_on m (fun a p b q => ?_) fun a b p q => by rw [map_add, mul_add]; exact add_mem p q
      rw [_root_.pow_succ, mul_right_comm _ _ ρ, map_mul, mul_mul_mul_comm]
      exact mul _ _ _ _ (mul_mem_mul (ih a p) (hρ b q).2)
  have he : ∀ j : Fin 1, X * (fun _ => l) j ∈ V := fun _ => hl
  have R : ∀ u, X * (l ^ B * u) ∈ V → u ∈ total_rank_sum hX he := fun u p => ⟨1, fun _ => B, by simpa [mul_comm, mul_left_comm] using p⟩
  obtain ⟨p, hp, q, hq, e1⟩ := delta_quadratic_membership schwarz_form_and_metric_smoothness o top (total_rank_sum hX he) (fun i => ⟨1, 0, by simpa [schwarz_form_and_metric_smoothness] using hV i⟩) (wronskian_det_derivation_valuation_bounds_6 D h / Θ)
  obtain ⟨P, P0, hP⟩ := transcendence_basis_ratio_clearing (transcendence_basis_glue tb (derivation_preserves_transcendence_basis f.tb eisenstein_lambert_series)) ((total_rank_sum hX he).restrictScalars k) (by
    rintro (b | i)
    exacts [(total_rank_sum hX he).algebraMap_mem _, R _ (hh i).1]) hp hq
  obtain ⟨γ, m⟩ := MvPolynomial.support_nonempty.2 P0
  rw [← e1] at hP
  obtain ⟨n, ν, hz⟩ := mul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => pow_mem (R (h i)⁻¹ (div_eq_mul_inv (l ^ B) (h i) ▸ (hh i).2)) (γ (.inr i) + 1)) hP
  simp only [inv_pow, Finset.prod_inv_distrib, Fin.prod_univ_one] at hz
  obtain ⟨P', γ', m', bounded_isotropic_set_cardinality, pair_five_eq_inv⟩ := multi_poly_index_map s ξ h P γ m
  have h_k_witness : ∏ i, ξ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => g.tb.1.ne_zero (.inr (.inl i))
  have s0 : algebraMap F S (∏ b, s b) ≠ 0 := (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun i _ => tb.1.ne_zero i)
  convert ext _ P' (algebraMap F S (∏ b, s b) * (ρ * (∏ i, ξ i) * algebraMap K S (X * (l * t) * X * v))) 1 (ν 0 + n + 1) c ((ν 0 + n + 1) * c + (ν 0 + n + 1) * w) d
    ((jacobian_compatibility_under_map tb f g h).trans_ne ((_root_.map_ne_zero _).2 eisenstein_lambert_series)) one_pos (Nat.mod_one _) γ' m' ?_ ?_ using 1
  · simp only [jacobian_compatibility_under_map tb f g h, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← map_prod, map_div₀, map_mul, map_pow]
    field_simp
  · rw [pow_one, one_mul, one_mul]
    exact joint_filter _ (hρ _ (by rw [add_comm, pow_add, sq]; exact mul_mem_mul (mul_mem_mul hε hX) fatou_component)).2
  · have a := mul_mem_mul (mul_mem_mul (mul_mem_mul hz (pow_mem_pow V hl (n + 1))) (pow_mem_pow V hX (2 * ν 0 + 1))) (pow_mem_pow _ fatou_component (ν 0 + n + 1))
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, show n + (n + 1) + (2 * ν 0 + 1) + e * (ν 0 + n + 1) = (ν 0 + n + 1) * (e + 2) by ring, mul_assoc _ _ ((X * l) ^ _), mul_assoc _ _ (X ^ _),
      show l ^ ν 0 * X ^ n * (X * l) ^ (n + 1) * X ^ (2 * ν 0 + 1) = (l * X ^ 2) ^ (ν 0 + n + 1) by ring] at a
    have b := joint_filter ((∏ b, s b) ^ (ν 0 + n + 1) / ∏ b, s b ^ (γ (.inl b) + 1)) (mul _ _ _ _ (mul_mem_mul (flat_energy _ _ a) (power_2 one mul ht (ν 0 + n + 1))))
    simp only [_root_.pow_succ _ (γ' _), Finset.prod_mul_distrib] at pair_five_eq_inv
    rw [div_mul_div_comm, pair_five_eq_inv, bounded_isotropic_set_cardinality, jacobian_compatibility_under_map tb f g h, map_mul, map_mul, map_mul, map_mul, rational_expression_rearrangement h_k_witness]
    simpa only [map_mul, map_div₀, map_pow, map_inv₀, mul_zero, add_zero] using b
theorem rank_bound_induction {τ τ' : Type} {b : τ → K} {u : τ' → K} {a : K} {m w lam W q : ℕ} {X : Fin q → K} (one' : 1 ∈ Ψ 1 0) (hx : ∀ i, algebraMap K S (x i) ∈ Ψ 0 1) (h_theta_ne_zero : Θ ≠ 0) (o : 1 ∈ range x)
    (top : adjoin F (range x) = ⊤) {A : Fin q → Set K} (hA : ∀ i, A i = (· / X i) '' range x) (ch : ∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (range u ⊆ A i ∨ ∃ (ε l : K) (h : κ → K) (B : ℕ), wronskian_det_derivation_valuation_bounds_6 D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A i ∧
      (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ (∀ j, l ^ B * h j ∈ A i ∧ l ^ B / h j ∈ A i) ∧ ∀ a ∈ insert 1 (range u), a / (ε * (wronskian_det_derivation_valuation_bounds_6 D h / ∏ i, h i) / Θ) ^ m ∈ A i))
    (block_to_move_alt : ∀ c, ∃ e, span F (range x) ^ (c + e) ≤ span F (range (X ^ c)) * span F (range x) ^ e) (hb : ∀ i, algebraMap K S (b i) ∈ Ψ w 0)
    (main_bounded_result : ∀ γ : σ → ℕ, (∀ i, γ i ≤ W) → algebraMap K S a * ∏ i, ξ i ^ γ i ∈ Ψ (lam * W) 0) :
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range u)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d := by
  have := char_zero_extension k F
  have : ∀ i, ∃ L ≠ (0 : K), (∀ ρ c d e, (∀ v ∈ span F (range x) ^ (e + 2), ρ * algebraMap K S v ∈ Ψ c d ∧ ρ * (∏ i, ξ i) * algebraMap K S v ∈ Ψ c d) →
      ∀ v ∈ span F (range x) ^ e, ρ * algebraMap K S (L * X i ^ 2 * v) ∈ Ψ (c + 1) d) ∧ ∀ a ∈ insert 1 (range u), X i * (a / L ^ m) ∈ span F (range x) := fun i => by
    obtain ⟨schwarz_form_and_metric_smoothness, hX, r⟩ := ch i
    replace hX : X i ∈ span F (range x) := subset_span hX
    have A_j_le_F : ∀ z ∈ A i, X i * z ∈ span F (range x) := by
      rw [hA]
      rintro _ ⟨z, p, rfl⟩
      rw [mul_div_cancel₀ _ schwarz_form_and_metric_smoothness]
      exact subset_span p
    rcases r with r | ⟨ε, l, h, B, eisenstein_lambert_series, le_E_j, convolution_shift_identity_witt_vector_measure, r, hh, hu⟩
    · refine ⟨1, one_ne_zero, fun ρ c d e p v m => ?_, ?_⟩
      · simpa only [mul_one, one_mul, add_zero] using mul _ _ _ _ (mul_mem_mul (p _ (by rw [add_comm, pow_add]; exact mul_mem_mul (pow_mem_pow _ hX 2) m)).1 one')
      · simp only [one_pow, div_one]
        rintro _ (rfl | p)
        · rwa [mul_one]
        · exact A_j_le_F _ (r p)
    obtain ⟨t, w', rfl, t0, ht, hε⟩ : ∃ t w', ε = l * t ∧ t ≠ 0 ∧ algebraMap K S t ∈ Ψ w' 0 ∧ X i * ε ∈ span F (range x) := by
      rcases r with rfl | ⟨rfl, j, r⟩
      · exact ⟨1, 0, (mul_one _).symm, one_ne_zero, by rwa [map_one], A_j_le_F _ convolution_shift_identity_witt_vector_measure⟩
      · exact ⟨l⁻¹, w, (mul_inv_cancel₀ le_E_j).symm, inv_ne_zero le_E_j, r ▸ hb j, by rwa [mul_one]⟩
    exact ⟨_, div_ne_zero (mul_ne_zero (mul_ne_zero le_E_j t0) (div_ne_zero eisenstein_lambert_series (Finset.prod_ne_zero_iff.2 fun j _ => (derivation_preserves_transcendence_basis f.tb eisenstein_lambert_series).1.ne_zero j))) h_theta_ne_zero,
      borel_step one mul tb f g ext (fun j => subset_span (Set.mem_range_self j)) o top schwarz_form_and_metric_smoothness hX (A_j_le_F _ convolution_shift_identity_witt_vector_measure) ht hε (fun j => ⟨A_j_le_F _ (hh j).1, A_j_le_F _ (hh j).2⟩) eisenstein_lambert_series, fun a p => A_j_le_F _ (hu a p)⟩
  choose L h_zero_smul st hg using this
  refine is_scalar_tower_map one mul o hx h_zero_smul st (fun i z p => (span_le (p := (span F (range x)).comap (LinearMap.mulLeft F (X i / L i ^ m)))).2 (fun a r => ?_) p) block_to_move_alt
    fun B p => Finset.prod_pow Finset.univ B ξ ▸ main_bounded_result (fun _ => B) fun _ => p
  change X i / L i ^ m * a ∈ span F (range x)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact hg i a r
end transcendence_main_conjectures.module_membership_psi.C
