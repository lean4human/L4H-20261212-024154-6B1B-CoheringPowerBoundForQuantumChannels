import Target

open scoped BigOperators NNReal Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

private abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ
private noncomputable def uniformState : M3 := fun _ _ => (1 : ℂ)/3
private noncomputable def amp : ℂ := (Real.sqrt (1/3 : ℝ) : ℂ)
private noncomputable def prepareK (a : Fin 3) : M3 := fun _ j => if j=a then amp else 0

private theorem amp_star : star amp=amp := by simp [amp]
private theorem amp_mul : amp*amp=(1:ℂ)/3 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤1/3 by norm_num)
  have eq : Real.sqrt (1/3:ℝ)*Real.sqrt (1/3:ℝ)=1/3 := by nlinarith
  unfold amp
  rw [← Complex.ofReal_mul,eq]
  norm_num

private theorem prepare_complete : (∑ a : Fin 3, (prepareK a).conjTranspose * prepareK a)=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prepareK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      amp_star, amp_mul]

private theorem prepare_output (ρ : M3) (h : ρ.trace=1) :
    (∑ a : Fin 3, prepareK a * ρ * (prepareK a).conjTranspose)=uniformState := by
  ext i j
  simp [prepareK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, uniformState]
  have tr : ρ 0 0+ρ 1 1+ρ 2 2=1 := by simpa [Matrix.trace,Fin.sum_univ_three] using h
  rw [show (starRingEnd ℂ) amp = amp from amp_star]
  linear_combination amp*amp*tr + amp_mul

private theorem uniform_idempotent : IsIdempotentElem uniformState := by
  unfold IsIdempotentElem
  ext i j
  simp [uniformState,Matrix.mul_apply]

private theorem uniform_selfadjoint : IsSelfAdjoint uniformState := by
  change star uniformState=uniformState
  ext i j
  simp [uniformState,Matrix.star_apply]

private theorem uniform_entropy_cfc :
    cfc (fun x : ℝ => x*Real.logb 2 x) uniformState=0 := by
  rw [← cfc_const_zero ℝ uniformState]
  apply cfc_congr
  intro x hx
  have h := uniform_idempotent.spectrum_subset ℝ hx
  rcases h with h|h
  · have hx0 : x=0 := by simpa using h
    simp [hx0]
  · have hx1 : x=1 := by simpa using h
    simp [hx1]

private theorem uniform_diagonal :
    Matrix.diagonal (fun i => uniformState i i) = algebraMap ℝ M3 (1/3 : ℝ) := by
  ext i j
  by_cases h : i=j
  · subst j; simp [uniformState,Matrix.algebraMap_matrix_apply]
  · simp [uniformState,h,Matrix.algebraMap_matrix_apply]

private theorem uniform_diag_entropy :
    -(Matrix.trace (cfc (fun x : ℝ => x*Real.logb 2 x)
      (Matrix.diagonal (fun i => uniformState i i)))).re = Real.logb 2 3 := by
  rw [uniform_diagonal,cfc_algebraMap]
  simp only [Matrix.trace,Fin.sum_univ_three,Matrix.diag_apply,Matrix.algebraMap_matrix_apply,Complex.coe_algebraMap,Complex.add_re]
  rw [show (1/3:ℝ) = (3:ℝ)⁻¹ by norm_num, Real.logb_inv]
  simp only [ite_true,Complex.ofReal_re]
  ring

private theorem uniform_l1 :
    (∑ i : Fin 3, ∑ j : Fin 3, if i=j then 0 else ‖uniformState i j‖)=2 := by
  norm_num [Fin.sum_univ_three,uniformState,norm_div]

private theorem log_three_bound : 3/2 < Real.logb 2 3 := by
  have h := Real.logb_lt_logb (show (1:ℝ)<2 by norm_num) (show (0:ℝ)<8 by norm_num) (show (8:ℝ)<9 by norm_num)
  rw [show (8:ℝ) = 2^3 by norm_num,show (9:ℝ) = 3^2 by norm_num,Real.logb_pow,Real.logb_pow] at h
  norm_num at h
  linarith


theorem wishpool_disproof : ¬wishpool_target_prop := by
  intro h
  specialize h 3 3 (by decide) prepareK prepare_complete
  dsimp only at h
  obtain ⟨powerL1,powerRel,hl,hr,hle⟩ := h
  obtain ⟨δ,hδ,heq⟩ := hl.1
  dsimp only at heq
  rw [prepare_output δ hδ.2.1,uniform_l1] at heq
  obtain ⟨δ',hδ',heq'⟩ := hr.1
  dsimp only at heq'
  rw [prepare_output δ' hδ'.2.1,uniform_diag_entropy,uniform_entropy_cfc] at heq'
  simp at heq'
  have hbound := (le_max_right powerRel (2*powerRel-1)).trans hle
  rw [←heq,←heq'] at hbound
  linarith [log_three_bound]
