#include <limits.h>

/*@ logic integer V(integer k); */

/*@
  // Preconditions:
  requires n > 0;
  requires \valid(a + (0 .. n-1));
  requires 0 <= k < n;
  requires 0 <= j < n;

  // The initial array matches V
  requires \forall integer i; 0 <= i < n ==> a[i] == V(i);

  // Post-conditions: elements at k and j are swapped
  ensures a[k] == V(j);
  ensures a[j] == V(k);
  
  // All other elements remain unchanged
  ensures \forall integer i; 0 <= i < n && i != k && i != j ==> 
            a[i] == V(i);

  assigns a[k], a[j];
*/
void swap_elements_satisfy(int *a, int n, int k, int j) {
    if (k != j) {
      unsigned int x = a[k];
      unsigned int y = a[j];

      x = x + y;
      y = x - y;
      x = x - y;

      a[k] = x;
      a[j] = y;
    }
}


/*@
  // Preconditions:
  requires n > 0;
  requires \valid(a + (0 .. n-1));
  requires 0 <= k < n;
  requires 0 <= j < n;

  // The initial array matches V
  requires \forall integer i; 0 <= i < n ==> a[i] == V(i);

  // Post-conditions: elements at k and j are swapped
  ensures a[k] == V(j);
  ensures a[j] == V(k);
  
  // All other elements remain unchanged
  ensures \forall integer i; 0 <= i < n && i != k && i != j ==> 
            a[i] == V(i);

  assigns a[k], a[j];
*/
void swap_elements_falsify(int *a, int n, int k, int j) {
    a[k] = a[k] + a[j];
    a[j] = a[k] - a[j];
    a[k] = a[k] - a[j];
}